import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FdPieces
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Transport
import Canon.Lemmas.CobordismProgram.Invertible.Postcomp

/-!
# Theories with values in a target of any size come from small targets

A symmetric monoidal functor out of a small source, with values in a target of any universe, takes
its values in a small piece of the target, which is the lift of a small target.  A morphism of the
piece is invertible there as soon as it is invertible in the whole target.  So what is known of
small targets about invertible values of a theory carries over to targets of any size.

## Main definitions

* `StandardForms.AnySize.liftTheory G W`: the theory with values in a target of any size that a
  theory `W` with values in a small target and a map `G` from the lift of the latter give.

## Main results

* `StandardForms.AnySize.isInvertible_of_curriedIncl`: invertibility of morphisms descends to small
  pieces.
* `StandardForms.AnySize.isInvertibleTheory_liftTheory`: the lift of an invertible theory is
  invertible.
* `StandardForms.AnySize.exists_liftTheory_eq`: every theory is such a lift, along a map under which
  only invertible morphisms become invertible.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ}

section Pieces

/-- The simplicial space of `j`-morphisms of the value at `⟨1⟩`, as a construction from uncurried
`Γ`-objects. -/
abbrev cellLineAt (n j : ℕ) :
    (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w}) ⥤ SimplicialObject SSet.{w} :=
  valueAt (1 : ℕ) ⋙ cellsFunctor j ⋙ (Functor.whiskeringRight _ _ _).obj
    ((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj (op ⦋0⦌))

/-- The levels of the simplicial spaces of `j`-morphisms have countable support. -/
theorem isCountablySupportedSpace_cellLineAt (j : ℕ) (a : SimplexCategoryᵒᵖ) :
    IsCountablySupportedSpace.{w} (levelAt (cellLineAt n j) a) :=
  hasSupportedLevels_valueAt (1 : ℕ) (op ((cellIndexFunctor j n).obj (a.unop, ⦋0⦌)))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- **Invertibility of morphisms descends to retracting subdiagrams**: a `j`-morphism of such a
subdiagram is invertible when it is invertible in the whole target. -/
theorem isInvertible_of_curriedIncl {Y : SubDiagram (Functor.uncurry.obj C)}
    (hY : RetractsCountable Y) {j : ℕ}
    (f : ((NUpleSimplicialSpace.cellLine j (Y.curried.obj (1 : ℕ))) _⦋1⦌) _⦋0⦌)
    (h : IsInvertible ((C.obj (1 : ℕ)).cellLine j)
      (((Y.curriedIncl.app (1 : ℕ)).app (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))).app
        (op ⦋0⦌) f)) :
    IsInvertible (NUpleSimplicialSpace.cellLine j (Y.curried.obj (1 : ℕ))) f :=
  (isSupportedPred_isInvertible (isCountablySupportedSpace_cellLineAt j)).of_incl
    (isCountablySupportedSpace_cellLineAt j _ _) hY f
    (CobordismProgram.isInvertible_app (Functor.currying.unitIso.app C).hom h)

end Pieces

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The theory with values in a target of any size that a theory `W` with values in a small target
and a map `G` from the lift of the small target give. -/
def liftTheory (G : liftGamma.{w} B ⟶ C) (W : (symmMonoidalFun A B).Obj) :
    (symmMonoidalFun (liftGamma.{w} A) C).Obj :=
  ((funPostcomp (liftGamma.{w} A) G).app (op (zeroIndex n))).app (op ⦋0⦌)
    (((symmMonoidalFunLiftIso A B).hom.app (op (zeroIndex n))).app (op ⦋0⦌) (ULift.up W))

/-- The lift keeps invertible objects. -/
theorem isInvertibleObj_liftGamma (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ)))
    {x : (B.obj (1 : ℕ)).Obj} (h : IsInvertibleObj B x) :
    IsInvertibleObj (liftGamma.{w} B) (ULift.up x) := by
  obtain ⟨y, p, e, h₀, h₁, h₂⟩ := h
  exact ⟨ULift.up y, ULift.up p, ULift.up e, (isEquivalentObj_liftGamma_iff hB _ _).2 h₀,
    (isEquivalentObj_liftGamma_iff hB _ _).2 h₁, (isEquivalentObj_liftGamma_iff hB _ _).2 h₂⟩

/-- The theory that an invertible theory `W` and `G` give is invertible. -/
theorem isInvertibleTheory_liftTheory (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ)))
    (G : liftGamma.{w} B ⟶ C) {W : (symmMonoidalFun A B).Obj}
    (h : symmMonoidalFun.IsInvertibleTheory W) :
    symmMonoidalFun.IsInvertibleTheory (liftTheory G W) := by
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · exact CobordismProgram.isInvertibleObj_app G (isInvertibleObj_liftGamma hB (h.1 x.down))
  · exact CobordismProgram.isInvertible_app G
      ((isInvertible_ulift_iff (X := (B.obj (1 : ℕ)).cellLine j) _).2 (h.2 j hj hjn f.down))

/-- **Theories come from small targets**: a symmetric monoidal functor out of a small source, with
values in a target of any size, comes from one to a small target along a map under which only
invertible morphisms become invertible. -/
theorem exists_liftTheory_eq (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} A) C).Obj) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (G : liftGamma.{w} B ⟶ C)
      (W : (symmMonoidalFun A B).Obj), IsSymmetricMonoidalComplete B ∧ liftTheory G W = Z ∧
        ∀ (j : ℕ) (f : (((B.obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌),
          IsInvertible ((C.obj (1 : ℕ)).cellLine j)
            (((G.app (1 : ℕ)).app (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
              (ULift.up f)) →
          IsInvertible ((B.obj (1 : ℕ)).cellLine j) f := by
  obtain ⟨T, hT, hT'⟩ := exists_symmMonoidalFun_support (isSmallDiagram_liftGamma A)
    (op (zeroIndex n)) (CobordismGeneral.Localisation.small_stdSimplex_obj ⦋0⦌)
    (SSet.yonedaEquiv.symm Z)
  obtain ⟨Y, hTY, hY, hret⟩ := exists_small_retractsCountable_gamma T hT
  obtain ⟨B, ⟨e⟩, hB, -⟩ := exists_target_iso_liftGamma Y.curried hY.small_curried
    (hret.isSymmetricMonoidalComplete_curried hC)
  obtain ⟨s, hs⟩ := hT' Y hTY
  let s' : (Δ[0] : SSet.{w}) ⟶ SSet.uliftFunctor.{w, 0}.obj (symmMonoidalFun A B).core :=
    s ≫ (funPostcomp (liftGamma.{w} A) e.inv).app (op (zeroIndex n)) ≫
      (symmMonoidalFunLiftIso A B).inv.app (op (zeroIndex n))
  have h : s' ≫ (symmMonoidalFunLiftIso A B).hom.app (op (zeroIndex n)) ≫
      (funPostcomp (liftGamma.{w} A) (e.hom ≫ Y.curriedIncl)).app (op (zeroIndex n)) =
        SSet.yonedaEquiv.symm Z := by
    rw [← hs]
    simp only [s', Category.assoc]
    refine congrArg (s ≫ ·) ?_
    show coherentNat.postcomp _ (Functor.uncurry.map e.inv) ≫
        coherentNat.postcomp _ (Functor.uncurry.map (e.hom ≫ Y.curriedIncl)) =
      coherentNat.postcomp _ (Functor.uncurry.map Y.curriedIncl)
    rw [← coherentNat.postcomp_comp, ← Functor.map_comp, Iso.inv_hom_id_assoc]
  refine ⟨B, e.hom ≫ Y.curriedIncl, (SSet.yonedaEquiv s').down, hB, ?_, fun j f hf => ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv h).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv Z))
  · have hf' := CobordismProgram.isInvertible_app e.inv (isInvertible_of_curriedIncl hret _ hf)
    refine (isInvertible_ulift_iff (X := (B.obj (1 : ℕ)).cellLine j) f).1
      ((congrArg (IsInvertible _) ?_).mp hf')
    exact congrArg (fun g : liftGamma.{w} B ⟶ liftGamma.{w} B => ((g.app (1 : ℕ)).app
      (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) (ULift.up f)) e.hom_inv_id

end StandardForms.AnySize
