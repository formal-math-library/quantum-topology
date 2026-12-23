import Canon.Lemmas.InfinityCat.Monadicity.FinalSection
import Canon.Lemmas.InfinityCat.Replacement.BaseSections

/-!
# Values of families of sections at the points of a diagram

Let `P` be a contravariant diagram over `K` with coCartesian sections of `q` over its values.  The
nerve relative to the diagram of these sections and the replacement of `P` lie over the same chains,
and a family of sections has values at the points with the same chain.

## Main definitions and results

* `SatakeTheory.pairing`: the values.
* `SatakeTheory.isCoCartesianEdge_pairing`: coCartesian families have coCartesian values.
* `SatakeTheory.pairing_baseFamily`: the values of a section over `K`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.replacement
open InfinityCat.Monadicity (lastValue)
open InfinityCat.MarkedPair (sectionsOver restriction familyOver)
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace SatakeTheory

variable {J : Type u} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{u}} {K L X S : SSet.{u}} {q : X ⟶ S}
  {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}

/-- The last objects of equal chains. -/
theorem lastObj_eq {n : ℕ} {c d : ComposableArrows J n} (h : c = d) :
    c.obj (Fin.last n) = d.obj (Fin.last n) :=
  congrArg (fun c => c.obj (Fin.last n)) h

/-- The value of a family of sections at a point with the same chain. -/
def pairValue {n : SimplexCategory} (r : RelativeNerveSimplex (sectionsDiagram q v ε) n)
    (s : ReplacementSimplex P n) (h : r.chain = s.chain) : X.obj (op n) :=
  (familyOver q (levelBase ε v (s.chain.obj (Fin.last n.len)))).app (op n)
    (s.value, lastValue r (lastObj_eq h))

/-- Values are natural. -/
theorem map_pairValue {m n : SimplexCategory} (θ : m ⟶ n)
    (r : RelativeNerveSimplex (sectionsDiagram q v ε) n)
    (s : ReplacementSimplex P n) (h : r.chain = s.chain)
    (r' : RelativeNerveSimplex (sectionsDiagram q v ε) m)
    (hr : r' = (relativeNerve (sectionsDiagram q v ε)).map θ.op r)
    (h' : r'.chain = (s.face θ).chain) :
    X.map θ.op (pairValue r s h) = pairValue r' (s.face θ) h' := by
  subst hr
  refine (NatTrans.naturality_apply (familyOver q (levelBase ε v _)) θ.op
    ((s.value, lastValue r (lastObj_eq h)) : (_ ⊗ (sectionsOver q _ : SSet.{u}) : SSet.{u}).obj
      (op n))).symm.trans ?_
  let e := s.chain.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m.len))))
  have he : eqToHom (lastObj_eq h').symm ≫ r.chain.map (homOfLE (Fin.le_last _)) ≫
      eqToHom (lastObj_eq h) = e := by
    have := Functor.congr_hom h.symm (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m.len))))
    exact this.symm
  have h₁ := (Monadicity.map_lastValue r θ (lastObj_eq h) (lastObj_eq h')).trans
    (congrArg (fun g => ((sectionsDiagram q v ε).map g).app (op m) _) he)
  refine (congrArg (fun t => (familyOver q (levelBase ε v _)).app (op m)
    ((P.obj _).map θ.op s.value, t)) h₁).trans ?_
  exact app_pair_of_whiskerLeft (MarkedPair.restriction_family (q := q) (P.map e.op)
    (map_op_levelBase e)) (op m) _ _

/-- The value in terms of the last object and the last value. -/
theorem pairValue_eq {n : SimplexCategory} {r : RelativeNerveSimplex (sectionsDiagram q v ε) n}
    {s : ReplacementSimplex P n} (h : r.chain = s.chain) {j : J}
    (hj : s.chain.obj (Fin.last n.len) = j) {y : (P.obj (op j)).obj (op n)} (hy : HEq s.value y)
    {z : (sectionsOver q (levelBase ε v j) : SSet.{u}).obj (op n)}
    (hz : lastValue r ((lastObj_eq h).trans hj) = z) :
    pairValue r s h = (familyOver q (levelBase ε v j)).app (op n) (y, z) := by
  subst hj hz
  obtain rfl := eq_of_heq hy
  rfl

section Map

variable (r : L ⟶ relativeNerve (sectionsDiagram q v ε)) (s : L ⟶ replacement P)

/-- The simplex of the replacement that a map assigns to a simplex. -/
abbrev pointAt {n : SimplexCategory} (x : L.obj (op n)) : ReplacementSimplex P n :=
  s.app (op n) x

variable {r s} in
/-- The chains of maps over the same chains. -/
theorem chain_eq (h : r ≫ Export.relativeNerve.proj _ = s ≫ replacement.proj P)
    {n : SimplexCategory} (x : L.obj (op n)) :
    (Monadicity.simplexAt r x).chain = (pointAt s x).chain :=
  Monadicity.simplexAt_chain r h x

variable (h : r ≫ Export.relativeNerve.proj _ = s ≫ replacement.proj P)

/-- The values of a family of sections at points with the same chains. -/
def pairing : L ⟶ X where
  app n := ↾fun x => pairValue (Monadicity.simplexAt r x) (pointAt s x) (chain_eq h x)
  naturality {n m} θ := ConcreteCategory.hom_ext _ _ fun x => by
    have hs : pointAt s (L.map θ x) = (pointAt s x).face θ.unop :=
      NatTrans.naturality_apply s θ x
    have key : ∀ (y y' : ReplacementSimplex P m.unop) (_ : y = y')
        (a : RelativeNerveSimplex (sectionsDiagram q v ε) m.unop) (ha : a.chain = y.chain)
        (ha' : a.chain = y'.chain), pairValue a y ha = pairValue a y' ha' := by
      rintro y _ rfl a _ _
      rfl
    exact (key _ _ hs _ (chain_eq h _)
      ((chain_eq h _).trans (congrArg ReplacementSimplex.chain hs))).trans
      (map_pairValue θ.unop _ _ (chain_eq h x) (Monadicity.simplexAt r (L.map θ x))
        (NatTrans.naturality_apply r θ x) _).symm

/-- The values lie over the base. -/
theorem pairing_comp : pairing r s h ≫ q = s ≫ desc ε ≫ v := by
  ext n x
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (MarkedPair.sectionFamily_comp (q := q)) n)
    _).trans ?_
  rw [MarkedPair.baseAt_fst]
  rfl

/-- Where the family of sections is coCartesian, its values are. -/
theorem isCoCartesianEdge_pairing [Quasicategory S] (hq : IsCoCartesianFibration q) {e : L _⦋1⦌}
    (he : IsCoCartesianEdge (Export.relativeNerve.proj _) (r.app _ e)) :
    IsCoCartesianEdge q ((pairing r s h).app _ e) :=
  MarkedPair.isCoCartesianEdge_sectionFamily_of_isInvertibleEdge hq.1 _ _
    (Monadicity.isInvertibleEdge_lastValue (fun _ => MarkedPair.quasicategory_sectionsOver hq.1 _)
      he (lastObj_eq (chain_eq h e)))

/-- The values are natural. -/
theorem comp_pairing {L' : SSet.{u}} (f : L' ⟶ L) : f ≫ pairing r s h =
    pairing (f ≫ r) (f ≫ s) (by rw [Category.assoc, h, Category.assoc]) :=
  rfl

end Map

/-- The values of sections over one value of the diagram, at the points of this value. -/
theorem pairing_valueIncl (j : J) (t : L ⟶ P.obj (op j))
    (y : L ⟶ sectionsOver q (levelBase ε v j)) :
    pairing (y ≫ Monadicity.valueIncl (sectionsDiagram q v ε) j) (t ≫ inclusion P j) rfl =
      lift t y ≫ familyOver q (levelBase ε v j) :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    pairValue_eq (s := pointAt (t ≫ inclusion P j) x) rfl (j := j) rfl HEq.rfl
      (Monadicity.lastValue_valueIncl (F := sectionsDiagram q v ε) j (k := n.unop) (y.app n x))

section Base

variable [Quasicategory S] (hq : IsCoCartesianFibration q) (s : L ⟶ replacement P)
  (t : L ⟶ (sectionsOver q v : SSet.{u}))

variable (v ε) in
/-- The sections over the base, as a family of sections over the values. -/
abbrev baseFamily :
    nerve J ⊗ (sectionsOver q v : SSet.{u}) ⟶ relativeNerve (sectionsDiagram q v ε) :=
  nerve J ◁ (restriction q (desc ε) (rfl : desc ε ≫ v = desc ε ≫ v) ≫ (sectionsIso v ε hq).hom) ≫
    familyOver _ (𝟙 (nerve J))

/-- The values of a section over the base are its values at the points of the base. -/
theorem pairing_baseFamily :
    pairing (lift (s ≫ replacement.proj P) t ≫ baseFamily v ε hq) s
        (by rw [Category.assoc, restriction_sectionsIso_proj, lift_fst]) =
      lift (s ≫ desc ε) t ≫ familyOver q v := by
  ext n x
  let y : ReplacementSimplex P n.unop := pointAt s x
  refine (congrArg (fun a => (familyOver q (levelBase ε v _)).app n (y.value, a))
    (lastValue_restriction hq (k := n.unop) y.chain (t.app n x) _)).trans ?_
  exact app_pair_of_whiskerLeft (MarkedPair.restriction_family (q := q)
    (ε.app (op (y.chain.obj (Fin.last n.unop.len)))) rfl) n y.value (t.app n x)

end Base

end SatakeTheory
