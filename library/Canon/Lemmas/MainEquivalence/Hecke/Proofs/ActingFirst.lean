import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptModule
import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# Colours that act first

A colour beside a module with labels acts on it with these labels.  Where the labels are forgotten,
the action begins with the one on the module without labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exists_heckeMap_comp`: a colour that acts acts first.
* `SatakeTheory.MainEquivalence.relabelFirst`, `isNodeBijective_relabelFirst`: a change of the labels
  before an operation keeps the nodes.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (mapOperation relabelModule)

namespace SatakeTheory.MainEquivalence

variable {n s : ℕ} {Z : HeckeActionOperad.{w}}

/-- A change of the labels of the module keeps the colours. -/
theorem isKeptColour_relabelModule {P : FactorisationOperad.{w}} {t : ℕ} (l : Fin s → Fin t)
    (x : Fin P.index.card) : IsKeptColour (relabelModule P l) x :=
  ⟨x, fun _ => ⟨fun h => Option.some_injective _ h, fun h => congrArg some h⟩, rfl, rfl,
    Function.bijective_id, fun _ _ h => h⟩

/-- **A colour that acts acts first**: what follows is a map of the module with its labels. -/
theorem exists_heckeMap_comp (p : ModuleFibre.withModule.{w} (heckeObject n).points s ⟶ Z)
    {l : Fin (n + 1) → Fin Z.size} (hl : p.act (0 : Fin 1) = some l) :
    ∃ q : moduleObject (n + 1) ⟶ Z, q.label = l ∧
      relabelModule (heckeObject n).points Fin.elim0 ≫ p = heckeMap n ≫ q := by
  have hn : ∀ a : Fin 1, p.points.index a = none := fun a =>
    p.index_of_act a (by rw [Subsingleton.elim a 0, hl]; rfl)
  let r : (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{w}) ⟶ Z.points :=
    { index := fun a => Fin.elim0 a
      label := fun a => Fin.elim0 a
      reflects := fun a => Fin.elim0 a
      isHecke_eq_false := fun a => Fin.elim0 a
      exists_eq_label := fun b hb j => by
        obtain ⟨a, h, -⟩ := p.points.exists_eq_label b hb j
        exact nomatch (hn a).symm.trans h
      before := fun _ _ a => Fin.elim0 a
      before_congr := fun _ _ _ _ => funext fun a => Fin.elim0 a
      meets_of_before := fun _ _ a => Fin.elim0 a
      acyclic := fun a => Fin.elim0 a
      before_trans := fun _ _ a => Fin.elim0 a
      before_total := fun _ _ a => Fin.elim0 a }
  let q : moduleObject (n + 1) ⟶ Z :=
    { points := r
      scalars := fun a => Fin.elim0 a
      act := fun a => Fin.elim0 a
      index_of_act := fun a => Fin.elim0 a
      cluster_of_act := fun a => Fin.elim0 a
      label := l
      before := fun a => Fin.elim0 a
      acting_of_before := fun a => Fin.elim0 a
      before_irrefl := fun a => Fin.elim0 a
      before_trans := fun a => Fin.elim0 a
      before_total := fun a => Fin.elim0 a }
  refine ⟨q, rfl, Hom.ext_of ?_ (funext fun i => Fin.elim0 i) (fun a => ?_)
    (funext fun i => Fin.elim0 i) fun a a' => ?_⟩
  · refine FactorisationOperad.Hom.ext_of (funext fun a => hn a)
      (fun a b h => nomatch (hn a).symm.trans h)
      fun b j a a' => iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨⟨-, h, -⟩, -⟩ := FactorisationOperad.Hom.meets_of_before _ b j a a' h
      exact nomatch (hn a).symm.trans h
    · obtain ⟨⟨-, h, -⟩, -⟩ := FactorisationOperad.Hom.meets_of_before _ b j a a' h
      exact nomatch h
  · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
    refine (compAct_of_index (relabelModule (heckeObject n).points Fin.elim0) p (b := (0 : Fin 1))
      rfl).trans ((congrArg (Option.map _) hl).trans (Eq.symm ?_))
    exact compAct_of_none (heckeMap n) q rfl
  · obtain rfl : a = a' := Subsingleton.elim (α := Fin 1) a a'
    exact iff_of_false (Hom.before_irrefl _ a) (Hom.before_irrefl _ a)

variable {P : FactorisationOperad.{w}} {t : ℕ} (l : Fin s → Fin t)
  (p : ModuleFibre.withModule.{w} P t ⟶ Z)

/-- The labels of the module are changed before an operation. -/
def relabelFirst : mapOperation (relabelModule P l ≫ p) ⟶ mapOperation p where
  pre := relabelModule P l
  post := 𝟙 Z
  fac := congrArg (relabelModule P l ≫ ·) (Category.comp_id p)
  map_root := congrFun (positionMap_id _ _) _

/-- **A change of the labels of the module before an operation** keeps the nodes. -/
theorem isNodeBijective_relabelFirst : LanglandsTheory.IsNodeBijective (relabelFirst l p) :=
  LanglandsTheory.Hecke.isNodeBijective_of_kept _ rfl (fun _ => rfl) fun x _ =>
    isKeptColour_relabelModule l x

end SatakeTheory.MainEquivalence
