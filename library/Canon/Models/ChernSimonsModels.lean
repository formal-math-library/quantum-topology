import Canon.Models.ToricCodePointed
import Canon.CategoryTheory.Monoidal.Module.Rex
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

/-!
# Small linear categories

Examples of `ℂ`-linear categories with finite colimits and of right exact functors between them: the
toric code, vector spaces and super vector spaces with the parity shift.

## Main definitions

* `ChernSimonsModels.toricRex`, `vecRex`, `svecRex`: these categories.
* `ChernSimonsModels.piHom`: the parity shift of super vector spaces.
* `ChernSimonsModels.unitHom`: the unit functor of the toric code.
-/

/-- The sign form `(-1)^{xy}` on `ℤ/2` of the Koszul rule. -/
def ComplementaryLemmas.koszulSign : PointedFusion.SignForm (ZMod 2) where
  b x y := if x = 1 ∧ y = 1 then -1 else 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

namespace ChernSimonsModels

noncomputable section

open CategoryTheory Limits PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

section GMat

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (σ : SignForm A)

/-- Every object of `GMat σ` is isomorphic to one whose basis labels are `Fin n`. -/
def finIso (X : GMat σ) :
    X ≅ (⟨⟨Fin (Fintype.card X.X.ι)⟩, X.deg ∘ (Fintype.equivFin X.X.ι).symm⟩ : GMat σ) :=
  GMat.permIso (Fintype.equivFin X.X.ι) (Fintype.equivFin X.X.ι).symm
    (Equiv.symm_apply_apply _) (Equiv.apply_symm_apply _)
    (fun a => by simp)

omit [Fintype A] in
/-- `GMat σ` has a small set of isomorphism classes and small hom-sets. -/
theorem essentiallySmall_gmat : EssentiallySmall.{0} (GMat σ) := by
  refine (essentiallySmall_iff _).2 ⟨?_, inferInstance⟩
  refine small_of_surjective
    (f := fun p : Σ n : ℕ, Fin n → A => toSkeleton (⟨⟨Fin p.1⟩, p.2⟩ : GMat σ)) ?_
  intro s
  obtain ⟨X, rfl⟩ := Quotient.exists_rep s
  exact ⟨⟨_, X.deg ∘ (Fintype.equivFin X.X.ι).symm⟩, Quotient.sound ⟨(finIso σ X).symm⟩⟩

/-- `GMat σ` has finite colimits (it is abelian). -/
theorem hasFiniteColimits_gmat : HasFiniteColimits (GMat σ) := inferInstance

/-- `GMat σ` as an object of `Cat_ℂ = RexCat ℂ`. -/
def gmatRex : RexCat.{0, 0, 1} ℂ :=
  @RexCat.mk ℂ _ { carrier := GMat σ } (hasFiniteColimits_gmat σ) (essentiallySmall_gmat σ)

end GMat

/-- The toric code, the pointed modular category on `(ℤ/2)²`, as an object of `Cat_ℂ`. -/
abbrev toricRex : RexCat.{0, 0, 1} ℂ := gmatRex ToricCodePointed.toricSign

/-- The trivial sign form on the one-element group. -/
def unitSign : SignForm Unit where
  b _ _ := 1
  add_left _ _ _ := rfl
  add_right _ _ _ := rfl
  sq _ _ := rfl
  two _ := rfl

/-- `Vec_ℂ`, graded by the one-element group, with trivial braiding: one simple object. -/
abbrev VecUnitGraded : Type 1 := GMat unitSign

/-- `Vec_ℂ` is modular: its `S`-matrix is the `1 × 1` matrix `(1)`. -/
theorem isModular_vecUnitGraded : RibbonCategory.IsModular VecUnitGraded :=
  GMat.isModular_of fun y hy => by
    funext g
    have := hy ()
    simpa [GMat.bc, unitSign] using this

/-- `Vec_ℂ` with the trivial grading as an object of `Cat_ℂ`. -/
abbrev vecRex : RexCat.{0, 0, 1} ℂ := gmatRex unitSign

/-- `Vec_ℂ` has exactly one simple class. -/
theorem card_simpleClass_vecUnitGraded : Nat.card (SimpleClass VecUnitGraded) = 1 := by
  rw [← Nat.card_congr (GMat.classEquiv (σ := unitSign))]
  simp

/-- The toric code has exactly four simple classes `1, e, m, ψ`. -/
theorem card_simpleClass_toric : Nat.card (SimpleClass ToricCodePointed.ToricCode) = 4 := by
  rw [← Nat.card_congr ToricCodePointed.label]
  simp

/-- Finite-dimensional super vector spaces with a basis of even and odd vectors.  The morphisms are
the even maps, and the braiding is that of the Koszul rule. -/
abbrev SVec : Type 1 := GMat ComplementaryLemmas.koszulSign

namespace SVec

/-- The even line `ℂ^{1|0}`: one basis vector, of parity `0`. -/
abbrev evenLine : SVec := GMat.simpleObj ComplementaryLemmas.koszulSign 0

/-- The odd line `ℂ^{0|1}`: one basis vector, of parity `1`. -/
abbrev oddLine : SVec := GMat.simpleObj ComplementaryLemmas.koszulSign 1

/-- The parity shift `Π`: every basis vector changes parity, and matrices are unchanged. -/
def shift : SVec ⥤ SVec where
  obj X := ⟨X.X, fun a => X.deg a + 1⟩
  map f := ⟨f.1, fun a b h => f.2 a b fun e => h (congrArg (· + 1) e)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The parity shift is additive. -/
instance : shift.Additive := { map_add := rfl }

/-- The parity shift is `ℂ`-linear. -/
instance : shift.Linear ℂ := { map_smul := fun _ _ => rfl }

/-- The parity shift sends the even line to the odd line. -/
theorem shift_evenLine : shift.obj evenLine = oddLine := rfl

/-- The parity shift is full. -/
instance : shift.Full :=
  ⟨fun f => ⟨⟨f.1, fun a b h => f.2 a b fun e => h (add_right_cancel e)⟩, rfl⟩⟩

/-- The parity shift is faithful. -/
instance : shift.Faithful where
  map_injective {_ _ f g} h := Subtype.ext (show (shift.map f).1 = (shift.map g).1 by rw [h])

/-- Every super vector space is the parity shift of one. -/
instance : shift.EssSurj :=
  ⟨fun Y => ⟨⟨Y.X, fun a => Y.deg a + 1⟩, ⟨GMat.permIso id id (fun _ => rfl) (fun _ => rfl)
    fun a => (CharTwo.add_cancel_right (Y.deg a) 1).symm⟩⟩⟩

/-- The parity shift is an equivalence. -/
instance : shift.IsEquivalence where

/-- The parity shift preserves finite colimits (it is an equivalence). -/
theorem preservesFiniteColimits_shift : Limits.PreservesFiniteColimits shift := inferInstance

end SVec

/-- Super vector spaces with the even maps as an object of `Cat_ℂ`. -/
def svecRex : RexCat.{0, 0, 1} ℂ := gmatRex ComplementaryLemmas.koszulSign

/-- The parity shift `Π` as a 1-morphism `sVect_ℂ ⟶ sVect_ℂ` of `Cat_ℂ`. -/
def piHom : svecRex ⟶ svecRex :=
  @RexCat.Hom.mk ℂ _ svecRex svecRex
    { functor := (SVec.shift : SVec ⥤ SVec)
      additive := (inferInstance : SVec.shift.Additive)
      linear := (inferInstance : SVec.shift.Linear ℂ) }
    SVec.preservesFiniteColimits_shift

/-- The 1-morphism `Π` has the parity shift as its functor. -/
theorem piHom_functor : piHom.functor = SVec.shift := rfl

/-- The unit functor `Vec_ℂ → ToricCode`: every basis vector is put in degree `0`, so `ℂ` goes to
the unit object. -/
def unitFunctor : VecUnitGraded ⥤ ToricCodePointed.ToricCode where
  obj X := ⟨X.X, fun _ => 0⟩
  map f := ⟨f.1, fun _ _ h => absurd rfl h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The degree-`0` part of a graded object, as an object of `Vec_ℂ`. -/
def degZero : ToricCodePointed.ToricCode ⥤ VecUnitGraded where
  obj Y := ⟨GMat.part Y 0, fun _ => ()⟩
  map g := ⟨fun a b => g.1 a.1 b.1, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩
  map_id _ := by
    apply Subtype.ext
    funext a b
    change (1 : Matrix _ _ ℂ) a.1 b.1 = (1 : Matrix _ _ ℂ) a b
    by_cases h : a = b
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun e => h (Subtype.ext e)]
  map_comp f g := by
    apply Subtype.ext
    funext a c
    exact GMat.sum_part f g a c.1

/-- The unit functor is left adjoint to taking the degree-`0` part. -/
def unitAdj : unitFunctor ⊣ degZero :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := ⟨fun a b => f.1 a b.1, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩
          invFun g := ⟨fun a b => if h : Y.deg b = 0 then g.1 a ⟨b, h⟩ else 0,
            fun a b h => dif_neg fun e => h e.symm⟩
          left_inv f := by
            apply Subtype.ext
            funext a b
            change (if h : Y.deg b = 0 then f.1 a b else 0) = f.1 a b
            split_ifs with h
            · rfl
            · exact (f.2 a b fun e => h e.symm).symm
          right_inv g := by
            apply Subtype.ext
            funext a b
            change (if h : Y.deg b.1 = 0 then g.1 a ⟨b.1, h⟩ else 0) = g.1 a b
            rw [dif_pos b.2]
            rfl }
      homEquiv_naturality_left_symm f g := by
        apply Subtype.ext
        funext a b
        change (if h : _ then ∑ c, f.1 a c * g.1 c ⟨b, h⟩ else 0) =
          ∑ c, f.1 a c * (if h : _ then g.1 c ⟨b, h⟩ else 0)
        split_ifs <;> simp
      homEquiv_naturality_right f g := by
        apply Subtype.ext
        funext a b
        exact GMat.sum_part (X := unitFunctor.obj _) f g ⟨a, rfl⟩ b.1 }

/-- The unit functor preserves finite colimits (it is a left adjoint). -/
theorem preservesFiniteColimits_unitFunctor : PreservesFiniteColimits unitFunctor :=
  have := unitAdj.isLeftAdjoint
  inferInstance

/-- The unit functor is additive. -/
theorem additive_unitFunctor : unitFunctor.Additive := { map_add := rfl }

/-- The unit functor is `ℂ`-linear. -/
theorem linear_unitFunctor : unitFunctor.Linear ℂ := { map_smul := fun _ _ => rfl }

/-- The unit functor `Vec_ℂ → ToricCode` as a 1-morphism `vecRex ⟶ toricRex` of `Cat_ℂ`. -/
def unitHom : vecRex ⟶ toricRex :=
  @RexCat.Hom.mk ℂ _ vecRex toricRex
    { functor := unitFunctor
      additive := additive_unitFunctor
      linear := linear_unitFunctor }
    preservesFiniteColimits_unitFunctor

end

end ChernSimonsModels

namespace ComplementaryLemmas

open CategoryTheory ChernSimonsModels PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- The even and the odd line are not isomorphic. -/
theorem isEmpty_evenLine_iso_oddLine : IsEmpty (SVec.evenLine ≅ SVec.oddLine) :=
  ⟨fun e => absurd (GMat.deg_eq_of_iso e () ()) (by decide)⟩

/-- There are exactly two simple super vector spaces up to isomorphism. -/
theorem card_simpleClass_sVec : Nat.card (SimpleClass SVec) = 2 := by
  rw [← Nat.card_congr (GMat.classEquiv (σ := koszulSign))]
  simp

/-- The parity shift `Π` is not isomorphic to the identity. -/
theorem isEmpty_piHom_iso : IsEmpty (piHom ≅ 𝟙 svecRex) :=
  ⟨fun e => isEmpty_evenLine_iso_oddLine.false
    (((⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩ : SVec.shift ≅ 𝟭 SVec).app SVec.evenLine).symm)⟩

/-- The parity shift is its own inverse. -/
theorem nonempty_piHom_comp_iso : Nonempty (piHom ≫ piHom ≅ 𝟙 svecRex) :=
  ⟨RexCat.Hom.isoMk (NatIso.ofComponents (F := SVec.shift ⋙ SVec.shift) (G := 𝟭 SVec)
    (fun X => GMat.permIso id id (fun _ => rfl) (fun _ => rfl)
      fun a => (CharTwo.add_cancel_right (X.deg a) 1).symm)
    fun f => Subtype.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm))⟩

end ComplementaryLemmas
