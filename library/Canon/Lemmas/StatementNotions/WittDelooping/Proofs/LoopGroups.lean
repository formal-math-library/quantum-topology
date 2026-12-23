import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.Zigzag
import Canon.Lemmas.StatementNotions.WittDelooping.Proofs.LoopClasses

/-!
# A superspace as the delooping of its loops

If the loops of a superspace `W` at all constant maps commute, then their classes form a functor to
abelian groups, and `W` is a delooping of it.  For every delooping, the elements of the groups are
the classes of maps to the loops, and the sum comes from a map `K × K ⟶ K` on the loops `K`.

## Main definitions

* `StatementNotions.combineMaps`: the map `x ↦ m (a x, b x)` of two maps `a` and `b` to `K`.
* `StatementNotions.loopDelooping`: a superspace as a delooping.
* `StatementNotions.Delooping.classesIso`: the elements of the groups as maps to the loops.

## Main results

* `StatementNotions.exists_loopMul`: the composition of loops comes from a map.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion FurtherProofs
open MultifusionClassification (mapSpaceComp)

noncomputable section

namespace StatementNotions

/-- The class of the map `x ↦ m (a x, b x)`.  All maps are equivariant up to coherent homotopy. -/
def combineMaps {X K : Superspace.{1}} [SSet.KanComplex K.X]
    (m : (Superspace.mapSpace (K.prod K) K) _⦋0⦌) (a b : (Superspace.mapSpace X K) _⦋0⦌) :
    SSet.π₀ (Superspace.mapSpace X K) :=
  SSet.π₀.mk ((mapSpaceComp X).app _ (m, Superspace.pair a b))

variable {W : Superspace.{1}} [SSet.KanComplex W.X]
  (o : Superspace.lift.obj (classifyingSuperspace .point) ⟶ W)

/-- **The composition of loops** comes from a map `K × K ⟶ K`. -/
theorem exists_loopMul : ∃ m : (Superspace.mapSpace
      ((loopSuperspace o).prod (loopSuperspace o)) (loopSuperspace o)) _⦋0⦌,
    ∀ {X : Superspace.{1}} (a b : (Superspace.mapSpace X (loopSuperspace o)) _⦋0⦌),
      autEquiv o X (combineMaps m a b) =
        autEquiv o X (SSet.π₀.mk a) * autEquiv o X (SSet.π₀.mk b) := by
  let p := Superspace.prodFst (loopSuperspace o) (loopSuperspace o)
  let q := Superspace.prodSnd (loopSuperspace o) (loopSuperspace o)
  obtain ⟨m, hm⟩ := SSet.π₀.mk_surjective ((autEquiv o _).symm
    (autEquiv o _ (SSet.π₀.mk (Superspace.toMapSpace p)) *
      autEquiv o _ (SSet.π₀.mk (Superspace.toMapSpace q))))
  refine ⟨m, fun {X} a b => ?_⟩
  refine (autEquiv_comp o m (Superspace.pair a b)).trans
    ((congrArg _ ((Equiv.eq_symm_apply _).1 hm)).trans ((map_mul _ _ _).trans (.symm ?_)))
  exact congrArg₂ (· * ·) (autEquiv_comp o (Superspace.toMapSpace p) (Superspace.pair a b))
    (autEquiv_comp o (Superspace.toMapSpace q) (Superspace.pair a b))

theorem mapAut_mapCatPre_id (X : Superspace.{1}) (a : Aut (constMap o X)) :
    (mapCatPre (𝟙 X) W).mapAut (constMap o X) a = a := by
  obtain ⟨x, rfl⟩ := (autEquiv o _).surjective a
  obtain ⟨m, rfl⟩ := SSet.π₀.mk_surjective x
  exact (autEquiv_mapSpacePre o (𝟙 X) (SSet.π₀.mk m)).symm

section

variable (hc : ∀ X (a b : Aut (constMap o X)), Commute a b)

/-- The loops at a constant map as an abelian group. -/
abbrev loopGroup (X : Superspace.{1}) : AddCommGroup (Additive (Aut (constMap o X))) :=
  @Additive.addCommGroup _ { mul_comm := hc X }

/-- The classes of loops as abelian groups. -/
def loopGroups : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj X := @AddCommGrpCat.of _ (loopGroup o hc (Superspace.lift.obj X.unop))
  map {X Y} f :=
    let _ := loopGroup o hc (Superspace.lift.obj X.unop)
    let _ := loopGroup o hc (Superspace.lift.obj Y.unop)
    AddCommGrpCat.ofHom
      ((mapCatPre (Superspace.lift.map f.unop) W).mapAut (constMap o _)).toAdditive
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => mapAut_mapCatPre_id o _ a)
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => Iso.ext
    (mapCatPre_map_map (Superspace.lift.map g.unop) (Superspace.lift.map f.unop) (Iso.hom a)))

/-- **A superspace is a delooping** if its loops at the constant maps commute. -/
def loopDelooping : Delooping (loopGroups o hc) where
  space := W
  zero := o
  loops _ := AddEquiv.refl _
  loops_map _ _ := rfl

end

/-- The elements of the groups are the classes of maps to the loops of a delooping. -/
def Delooping.classesIso {h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}} (W : Delooping h) :
    h ⋙ forget AddCommGrpCat ≅ Superspace.lift.op ⋙ mapClasses (loopSuperspace W.zero) :=
  NatIso.ofComponents (fun X => ((W.loops X.unop).toEquiv.trans
    (Additive.toMul.trans (autEquiv W.zero _).symm)).toIso) fun {X Y} f => by
    ext a
    refine (congrArg (autEquiv W.zero _).symm (congrArg Additive.toMul
      (W.loops_map f.unop a))).trans ((Equiv.symm_apply_eq _).2 ?_)
    exact ((autEquiv_mapSpacePre W.zero (Superspace.lift.map f.unop) _).trans
      (congrArg _ ((autEquiv W.zero _).apply_symm_apply _))).symm

end StatementNotions
