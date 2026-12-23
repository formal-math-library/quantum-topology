import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepTransport
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.RatioIso

/-!
# The action of a colour at labels of a module and its Hecke map

A chain on the curve by which a colour acts at labels of a module is isomorphic to one by which it
acts on the module without labels, which gets the labels then.  So it has a part over the Hecke map,
with the same disc.

## Main definitions

* `SatakeTheory.HeckeTransport.gainedColour`: the disc of both.

## Main results

* `SatakeTheory.HeckeTransport.exists_actedModule_hom`
* `SatakeTheory.HeckeTransport.exists_actedChain`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.Hecke DerivedGeometry InfinityCat
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor (actedModule toColourAction toHeckeMap isStep_actedModule)
open LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.HeckeTransport

section Operations

variable {n s : ℕ}

variable (n s) in
/-- The identity of a colour beside a module without labels, which gets labels. -/
abbrev gainedColour : ColourOperation.{u + 1} :=
  ⟨besideLabels n 0, besideLabels n s, relabelModule _ Fin.elim0, (0 : Fin 1)⟩

variable (n s) in
/-- Its part beside the module with the labels. -/
def toLabels : gainedColour.{u} n s ⟶ labelsColour.{u} n s :=
  (⟨relabelModule _ Fin.elim0, 𝟙 _,
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _),
    congrFun (positionMap_id (π := toFinPtd) _) _⟩ :
      (gainedColour.{u} n s).whole ⟶ (labelsColour.{u} n s).whole)

variable (n s) in
/-- Its part beside the module without labels. -/
def toNoLabels : gainedColour.{u} n s ⟶ labelsColour.{u} n 0 :=
  (⟨𝟙 _, relabelModule _ Fin.elim0, (Category.id_comp _).trans (Category.id_comp _), rfl⟩ :
    (gainedColour.{u} n s).whole ⟶ (labelsColour.{u} n 0).whole)

variable (e : Fin (n + 1) → Fin s)

/-- It is the part of the colour that acts. -/
def toGained : CrossMap (actedModule.{u} n e) (gainedColour.{u} n s) :=
  ⟨𝟙 _, colourAction n e, (Category.id_comp _).trans (heckeMap_comp_relabelModule n e).symm, rfl⟩

theorem toGained_toLabels : (toGained.{u} e).postcomp (toLabels n s) =
    CrossMap.precomp (toColourPart.{u} e) (toColourAction n e) :=
  Operation.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem toGained_toNoLabels : (toGained.{u} e).postcomp (toNoLabels n s) =
    (toHeckeColour.{u} n).precomp (toHeckeMap n e) :=
  Operation.Hom.ext rfl (heckeMap_comp_relabelModule n e).symm

/-- A square of operations along identifications. -/
theorem postcomp_eq_of_heq {ρ ρ' σ σ' : ModuleOperation.{u + 1}} (h : ρ' = ρ) (h' : σ' = σ)
    {t : ρ ⟶ σ} {g : ρ' ⟶ σ'} (hg : g = eqToHom h ≫ t ≫ eqToHom h'.symm)
    {κ τ : ColourOperation.{u + 1}} {x : CrossMap ρ κ} {p : κ ⟶ τ} {y : CrossMap σ τ}
    {y' : CrossMap σ' τ} (hy : HEq y' y) (w : x.postcomp p = y.precomp t) :
    (x.precomp (eqToHom h)).postcomp p = y'.precomp g := by
  subst h h'
  obtain rfl := eq_of_heq hy
  obtain rfl : g = t := hg.trans (by simp)
  exact (congrArg (fun z => CrossMap.postcomp z p)
    (Category.id_comp (obj := Operation toFinPtd.{u + 1}) x)).trans w

end Operations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n s : ℕ}
  {e : Fin (n + 1) → Fin s}

/-- **A chain by which a colour acts at labels of a module** is isomorphic to one by which it acts
on the module without labels. -/
theorem exists_actedModule_hom
    (a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} n e))).obj) :
    ∃ (a' : (curveFibre X (hopfGroup k H) (actedModule.{u} n e)).obj) (g : a'.1 ⟶ a.1),
      IsIso (GlobalChain.Hom.map g) ∧ GlobalChain.Hom.operation g =
        eqToHom (operation_eq a') ≫ toColourAction n e ≫ eqToHom (operation_eq a).symm := by
  let P := (stepFunctor X H (isStep_colourAction.{u} e)).obj a
  obtain ⟨a', ea, G, hG, hx⟩ := exists_hom_stepFunctor (isStep_actedModule.{u} n e)
    (R := a.1.algebra) (fun i => a.1.points (labelAt a i)) P.modification
  have : IsIso ((heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p.map G) := by
    have h : (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p.map G = eqToHom ea := hG
    rw [h]
    exact (eqToIso ea).isIso_hom
  have := (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).isStronglyCocartesian G
  have hi : IsIso G := Functor.IsStronglyCocartesian.isIso_of_base_isIso
    (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p
    ((heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).p.map G) G
  obtain ⟨m, hm₁, -⟩ := hi.out
  have hm : eqToHom ea ≫ HeckePoint.Hom.map m = 𝟙 a.1.algebra :=
    (congrArg (· ≫ HeckePoint.Hom.map m) hG.symm).trans
      (congrArg (fun m => HeckePoint.Hom.map m) hm₁)
  obtain ⟨o, ho⟩ : ∃ o : a'.1.operation ⟶ a.1.operation, o =
    eqToHom (operation_eq a') ≫ toColourAction n e ≫ eqToHom (operation_eq a).symm := ⟨_, rfl⟩
  have hoa : o ≫ eqToHom (operation_eq a) = eqToHom (operation_eq a') ≫ toColourAction n e :=
    (congrArg (· ≫ _) ho).trans (eqToHom_conj_comp_eqToHom _ _ _ _ _)
  have hcut (c) : cutAt a' (c.lift (toColourAction n e)) = (cutAt a c).lift o := by
    rw [cutAt, cutAt, lift_lift, lift_lift, hoa]
  have hnode (N) : nodeAt a' (N.lift (toColourAction n e)) = (nodeAt a N).lift o := by
    rw [nodeAt, nodeAt, ← GlobalNode.lift_comp, ← GlobalNode.lift_comp, hoa]
  have hlabel (i) : labelAt a' i = ModuleOperation.labelMap o (labelAt a i) :=
    show ModuleOperation.labelMap (eqToHom (operation_eq a') ≫ toColourAction n e) i =
      ModuleOperation.labelMap (o ≫ eqToHom (operation_eq a)) i by rw [hoa]
  have hs := (congrArg (cutAt a') (CoarseFunctor.start_eq_lift (toColourAction n e)
    fun _ => rfl)).trans (hcut _)
  have hf := (congrArg (cutAt a') (CoarseFunctor.finish_eq_lift (toColourAction n e)
    fun _ => rfl)).trans (hcut _)
  have hn := (congrArg (nodeAt a') (CoarseFunctor.offNode_eq_lift (l := actionLabels.{u} e)
    (CoarseFunctor.start_eq_lift (toColourAction n e) fun _ => rfl) fun _ => rfl)).trans (hnode _)
  have hp (i : Fin s) : testHom (HeckePoint.Hom.map m) ≫
      a'.1.points (ModuleOperation.labelMap o (labelAt a i)) = a.1.points (labelAt a i) := by
    have h₁ := (congrArg a'.1.points (hlabel i).symm).trans (hx i)
    refine (congrArg (testHom (HeckePoint.Hom.map m) ≫ ·) h₁).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.1.points (labelAt a i))
      ((PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom hm))).trans ?_)
    exact (congrArg (· ≫ _) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)
  obtain ⟨g, rfl, hg⟩ := exists_chainHom_of_pointHom
    ((isStep_colourAction.{u} e).of_eq (operation_eq a)) o (start_lift_eqToHom (operation_eq a))
    (finish_lift_eqToHom (operation_eq a)) (offNode_lift_eqToHom (operation_eq a)) hs hf hn m
    fun i => by
      obtain ⟨i, rfl⟩ := labelAt_surjective a i
      exact (hp i).symm
  refine ⟨a', g, ?_, ho⟩
  have h : GlobalChain.Hom.map g = HeckePoint.Hom.map m := congrArg (fun m => HeckePoint.Hom.map m)
    (hg (congrArg Subtype.val hs).le (congrArg Subtype.val hf).le hn.le fun i => hlabel _)
  rw [h, (eqToHom_comp_iff ea _ _).1 hm, Category.comp_id]
  exact (eqToIso ea.symm).isIso_hom

/-- **A chain by which a colour acts at labels of a module has a part over the Hecke map**, up to an
isomorphism, with the same disc. -/
theorem exists_actedChain
    (a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} n e))).obj)
    {o : CrossMap a.1.operation (labelsColour.{u} n s)} (ho : HEq o (toColourPart.{u} e)) :
    ∃ (A : GlobalChain.{u, u + 1} X (hopfGroup k H)) (g : A ⟶ a.1)
      (q : CrossMap A.operation (gainedColour.{u} n s))
      (p : A.operation ⟶ mapOperation (heckeMap n)), IsIso (GlobalChain.Hom.map g) ∧
        q.postcomp (toLabels n s) = o.precomp (GlobalChain.Hom.operation g) ∧
          q.postcomp (toNoLabels n s) = (toHeckeColour n).precomp p := by
  obtain ⟨a', g, hg, hgo⟩ := exists_actedModule_hom a
  refine ⟨a'.1, g, (toGained e).precomp (eqToHom (operation_eq a')),
    eqToHom (operation_eq a') ≫ toHeckeMap n e, hg,
    postcomp_eq_of_heq (operation_eq a') (operation_eq a) hgo ho (toGained_toLabels e), ?_⟩
  refine postcomp_eq_of_heq (operation_eq a') rfl ?_ HEq.rfl (toGained_toNoLabels e)
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

end SatakeTheory.HeckeTransport

end
