import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FittedMaps

/-!
# Families of pairs of bundles as chains, and their moves

A family of pairs of bundles with roots that agree on a part of the curve, with points off the part,
is a family of chains in which one colour acts at these points.  A map of such families that keeps
the pairs and moves the points gives maps of the chains over the map of the operations.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PairLabels`: points off the part for a family of pairs.
* `SatakeTheory.MainEquivalence.PairLabels.chains`: their chains.
* `SatakeTheory.MainEquivalence.PairLabels.Move`: maps of families that move the points.
* `SatakeTheory.MainEquivalence.PairLabels.Move.hom`: the moves of chains.
* `SatakeTheory.MainEquivalence.PairLabels.Move.hom_naturality`,
  `SatakeTheory.MainEquivalence.PairLabels.Move.hom_comp`: they are natural and compose.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

/-- Maps between identified maps. -/
theorem eq_conj_of_eq_conj {C : Type*} [Category* C] {a a' b b' c c' : C} {ha : a = a'}
    {hb : b = b'} {hc : a = c} {hc' : c' = b} {m : a' ⟶ b'} {n : a ⟶ b} {g : c ⟶ c'}
    (e : eqToHom ha ≫ m = n ≫ eqToHom hb) (e' : n = eqToHom hc ≫ g ≫ eqToHom hc') :
    m = eqToHom (ha.symm.trans hc) ≫ g ≫ eqToHom (hc'.trans hb) := by
  subst ha hb hc hc' e'
  simpa using e

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {ι ι' ι'' : Type u} [Fintype ι] [Fintype ι']
  [Fintype ι''] {ρ ρ' ρ'' : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {l' : ι' → Fin ρ'.tgt.size} {l'' : ι'' → Fin ρ''.tgt.size} {D D' D'' : ClassicalPrestack k}

/-- Points off the part for all pairs of a family of pairs. -/
structure PairLabels (β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory)
    (l : ι → Fin ρ.tgt.size) where
  /-- The points. -/
  point (a : D.obj) : Fin ρ.tgt.size → (testScheme (β.obj a).fst.point.fst.algebra ⟶ X)
  point_map {a b : D.obj} (f : a ⟶ b) (j) :
    point b j = testHom (BunPoint.Hom.map (β.map f).fst.point.fst) ≫ point a j
  off (a : D.obj) : ∃ o : graphsComplement (fun i => point a (l i)) ⟶
    familyPullback p ((β.obj a).fst.point.snd.2 ≫ (β.obj a).fst.point.iso.inv),
      o ≫ familyPullbackToCurve v _ = graphsComplementι _

namespace PairLabels

variable {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory} (z : PairLabels β l)
  (h : IsStep l)

/-- A chain of one step for a pair of the family. -/
def fitted (a : D.obj) : FittedChain h (β.obj a) (z.point a) :=
  (exists_fittedChain h (β.obj a) (z.point a) (z.off a)).some

variable [Mono (lift v p)]

theorem exists_map {a b : D.obj} (f : a ⟶ b) :
    ∃ m, IsFittedHom (z.fitted h a) (z.fitted h b) (𝟙 ρ) (β.map f) m :=
  exists_isFittedHom _ _ (.id l) (z.point_map f) (z.off a)

/-- The map of chains of a map of the family. -/
def map {a b : D.obj} (f : a ⟶ b) : (z.fitted h a).chain.1 ⟶ (z.fitted h b).chain.1 :=
  (z.exists_map h f).choose

theorem isFittedHom_map {a b : D.obj} (f : a ⟶ b) :
    IsFittedHom (z.fitted h a) (z.fitted h b) (𝟙 ρ) (β.map f) (z.map h f) :=
  (z.exists_map h f).choose_spec

theorem map_id (a : D.obj) : z.map h (𝟙 a) = 𝟙 _ :=
  (z.isFittedHom_map h (𝟙 a)).unique ((β.map_id a).symm ▸ .id) (.id l)

theorem map_comp {a b c : D.obj} (f : a ⟶ b) (g : b ⟶ c) :
    z.map h (f ≫ g) = z.map h f ≫ z.map h g := by
  have e := (z.isFittedHom_map h f).comp (z.isFittedHom_map h g) (.id l) (.id l)
  rw [Category.comp_id, ← CategoryTheory.Functor.map_comp] at e
  exact (z.isFittedHom_map h (f ≫ g)).unique e (.id l)

/-- **The chains of one step of a family of pairs.** -/
def chains : D.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory where
  obj a := (z.fitted h a).chain
  map f := ⟨z.map h f, IsHomLift.of_fac' _ _ _ (z.fitted h _).chain.2 (z.fitted h _).chain.2
    ((z.isFittedHom_map h f).operation.trans (by simp))⟩
  map_id a := Subtype.ext (z.map_id h a)
  map_comp f g := Subtype.ext (z.map_comp h f g)
  w := CategoryTheory.Functor.ext (fun a => (z.fitted h a).algebra_eq.symm.trans (β.w_obj a))
    fun a b f => by
      have e₁ := (z.isFittedHom_map h f).map_eq (.id l)
      have e₂ := CategoryTheory.Functor.congr_hom β.w f
      exact eq_conj_of_eq_conj e₁ e₂

/-- A map of families that keeps the pairs and moves the points along a map of the operations. -/
structure Move {β' : D'.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}
    (z' : PairLabels β' l') (w : ρ ⟶ ρ') where
  /-- The map. -/
  map : D.toBasedCategory ⥤ᵇ D'.toBasedCategory
  comp_eq (a : D.obj) : β.obj a = β'.obj (map.obj a)
  map_eq {a b : D.obj} (f : a ⟶ b) :
    β.map f ≫ eqToHom (comp_eq b) = eqToHom (comp_eq a) ≫ β'.map (map.map f)
  point_eq (a : D.obj) (j) : z'.point (map.obj a) j =
    testHom (BunPoint.Hom.map (eqToHom (comp_eq a)).fst.point.fst) ≫
      z.point a (ModuleOperation.labelMap w j)

/-- The same pairs with the same points in another order. -/
def Move.ofPoints {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}
    {z : PairLabels β l} {z' : PairLabels β l'} {w : ρ ⟶ ρ'}
    (h : ∀ a j, z'.point a j = z.point a (ModuleOperation.labelMap w j)) : z.Move z' w where
  map := BasedFunctor.id _
  comp_eq _ := rfl
  map_eq _ := (Category.comp_id _).trans (Category.id_comp _).symm
  point_eq a j := (h a j).trans
    ((congrArg (· ≫ _) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)).symm

/-- Maps of the parameters along which the pairs are restricted are such maps. -/
def Move.ofComp {s : D.toBasedCategory ⥤ᵇ D'.toBasedCategory}
    {β' : D'.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}
    {z : PairLabels (s.comp β') l} {z' : PairLabels β' l'} {w : ρ ⟶ ρ'}
    (h : ∀ a j, z'.point (s.obj a) j = z.point a (ModuleOperation.labelMap w j)) :
    z.Move z' w where
  map := s
  comp_eq _ := rfl
  map_eq _ := (Category.comp_id _).trans (Category.id_comp _).symm
  point_eq a j := (h a j).trans
    ((congrArg (· ≫ _) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)).symm

end PairLabels

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Parts off the points of identified pairs. -/
theorem exists_off_of_eq {y y' : (rootedPairsOff L p v).obj} (e : y = y')
    {x : ι → (testScheme y.fst.point.fst.algebra ⟶ X)}
    {x' : ι → (testScheme y'.fst.point.fst.algebra ⟶ X)}
    (hx : ∀ i, x' i = testHom (BunPoint.Hom.map (eqToHom e).fst.point.fst) ≫ x i)
    (h : ∃ o : graphsComplement x' ⟶
      familyPullback p (y'.fst.point.snd.2 ≫ y'.fst.point.iso.inv),
        o ≫ familyPullbackToCurve v _ = graphsComplementι _) :
    ∃ o : graphsComplement x ⟶
      familyPullback p (y.fst.point.snd.2 ≫ y.fst.point.iso.inv),
        o ≫ familyPullbackToCurve v _ = graphsComplementι _ := by
  subst e
  obtain rfl : x' = x := funext fun i => (hx i).trans (by
    change testHom (𝟙 y.fst.point.fst.algebra) ≫ x i = _
    simp [testHom])
  exact h

namespace PairLabels

variable {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}
  {β' : D'.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}
  {β'' : D''.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory} {z : PairLabels β l}
  {z' : PairLabels β' l'} {z'' : PairLabels β'' l''} (h : IsStep l) (h' : IsStep l')
  (h'' : IsStep l'') [Mono (lift v p)] {w : ρ ⟶ ρ'} (s : z.Move z' w) (hk : KeepsStep l l' w)

include hk in
theorem Move.exists_hom (a : D.obj) : ∃ m, IsFittedHom (z.fitted h a)
    (z'.fitted h' (s.map.obj a)) w (eqToHom (s.comp_eq a)) m :=
  exists_isFittedHom _ _ hk (s.point_eq a)
    (exists_off_of_eq (s.comp_eq a) (fun i => s.point_eq a (l' i)) (z'.off (s.map.obj a)))

/-- The map of chains of a move. -/
def Move.hom (a : D.obj) : (z.fitted h a).chain.1 ⟶ (z'.fitted h' (s.map.obj a)).chain.1 :=
  (s.exists_hom h h' hk a).choose

theorem Move.isFittedHom_hom (a : D.obj) :
    IsFittedHom (z.fitted h a) (z'.fitted h' (s.map.obj a)) w (eqToHom (s.comp_eq a))
      (s.hom h h' hk a) :=
  (s.exists_hom h h' hk a).choose_spec

/-- **Moves of chains are natural.** -/
theorem Move.hom_naturality {a b : D.obj} (f : a ⟶ b) :
    z.map h f ≫ s.hom h h' hk b = s.hom h h' hk a ≫ z'.map h' (s.map.map f) := by
  have e₁ := (z.isFittedHom_map h f).comp (s.isFittedHom_hom h h' hk b) (.id l) hk
  have e₂ := (s.isFittedHom_hom h h' hk a).comp (z'.isFittedHom_map h' (s.map.map f)) hk
    (.id l')
  rw [Category.id_comp, s.map_eq f] at e₁
  rw [Category.comp_id] at e₂
  exact e₁.unique e₂ hk

/-- **Moves of chains compose.** -/
theorem Move.hom_comp {w' : ρ' ⟶ ρ''} {w'' : ρ ⟶ ρ''} (hw : w ≫ w' = w'') (s' : z'.Move z'' w')
    (s'' : z.Move z'' w'') (hk' : KeepsStep l' l'' w') (hk'' : KeepsStep l l'' w'') (a : D.obj)
    (e : s'.map.obj (s.map.obj a) = s''.map.obj a) :
    s''.hom h h'' hk'' a =
      s.hom h h' hk a ≫ s'.hom h' h'' hk' (s.map.obj a) ≫ z''.map h'' (eqToHom e) := by
  have e₁ := (s.isFittedHom_hom h h' hk a).comp ((s'.isFittedHom_hom h' h'' hk'
    (s.map.obj a)).comp (z''.isFittedHom_map h'' (eqToHom e)) hk' (.id l'')) hk
    (by rwa [Category.comp_id])
  rw [Category.comp_id, hw, eqToHom_map, eqToHom_trans, eqToHom_trans] at e₁
  exact (s''.isFittedHom_hom h h'' hk'' a).unique e₁ hk''

end PairLabels

end SatakeTheory.MainEquivalence

end
