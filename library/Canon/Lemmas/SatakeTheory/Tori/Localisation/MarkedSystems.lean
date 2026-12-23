import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleReadings

/-!
# Marks among marks of tuples over operations

A family of tuples over operations with marked labels of the outputs has a tuple of marks.  Marks
among these marks give the same tuple as when they are read directly, also when the operations are
those of another category.  If all labels are marked, the set of the marks is that of all entries.

## Main definitions and results

* `SatakeTheory.markedTuple_tuplesDiagonal`, `SatakeTheory.markedTuple_tupleMarked`: marks among marks.
* `SatakeTheory.markedSystems`: the local systems with the tuples of marks of spectral points.
* `SatakeTheory.markedSystems_tupleChange`, `SatakeTheory.markedSystems_withTuplesMarked`: marks among
  their marks.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  CartesianMonoidalCategory LanglandsStatement
open LanglandsTheory.ModuleLabels (HasModuleOutput)
open LanglandsTheory.SpectralFibration (tupleChains)
open LanglandsSpectral (tupleMarks lowerElements)

noncomputable section

namespace SatakeTheory

/-- Equal tuples over operations have the same points. -/
private theorem point_eq_of_element_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {ρ ρ' : HeckeOperation.{u}} {R : CommAlgCat.{u} k} {x : HeckeTuple X (ρ, R)}
    {x' : HeckeTuple X (ρ', R)}
    (h : (⟨(ρ, R), ⟨x⟩⟩ : (heckeTupleFunctor X).Elements) = ⟨(ρ', R), ⟨x'⟩⟩)
    {i i'} (hi : i.val = i'.val) : x.1 i = x'.1 i' := by
  obtain rfl : ρ = ρ' := congrArg (fun e => e.1.1) h
  obtain rfl : x = x' := congrArg ULift.down (eq_of_heq (Sigma.mk.inj h).2)
  exact congrArg x.1 (Fin.ext hi)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C C' : Type (u + 1)}
  [Category.{0} C] [Category.{0} C'] {T : C ⥤ HeckeOperation.{u}} {T' : C' ⥤ HeckeOperation.{u}}
  {F : CommAlgCat.{u} k ⥤ Type u} {K : SSet.{u + 1}} {c : K ⟶ nerve C} {c' : K ⟶ nerve C'}
  {q : K ⟶ (heckeTuples X).left} (h : c ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _)
  (h' : c' ≫ nerveMap T' = q ≫ (heckeTuples X).hom ≫ fst _ _)

/-- The points that a family of tuples has depend on its single tuples alone. -/
theorem readDeRham_congr {α : operationOver k T ⋙ heckeTupleFunctor X ⟶ pointsOver C F}
    {α' : operationOver k T' ⋙ heckeTupleFunctor X ⟶ pointsOver C' F}
    (hα : ∀ (v : K _⦋0⦌) (R : CommAlgCat.{u} k)
      (x : HeckeTuple X (T.obj (nerveEquiv (c.app _ v)), R))
      (x' : HeckeTuple X (T'.obj (nerveEquiv (c'.app _ v)), R)),
      (∀ i i', i.val = i'.val → x.1 i = x'.1 i') →
        (α.app (_, R) ⟨x⟩).down = (α'.app (_, R) ⟨x'⟩).down) :
    readDeRham α h = readDeRham α' h' := by
  refine deRham_hom_ext ((readDeRham_proj α h).trans (readDeRham_proj α' h').symm) fun v => ?_
  obtain ⟨a, ha⟩ : ∃ a, nerveEquiv ((OutputReading.elements h).app _ v) = a := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a, nerveEquiv ((OutputReading.elements h').app _ v) = a := ⟨_, rfl⟩
  have h₁ : a.1.1 = nerveEquiv (c.app _ v) := (congrArg (fun a => a.1.1) ha).symm.trans (congrArg
    (fun f : K ⟶ nerve (C × CommAlgCat.{u} k) => (nerveEquiv (f.app _ v)).1)
      (OutputReading.elements_π h))
  have h₁' : a'.1.1 = nerveEquiv (c'.app _ v) :=
    (congrArg (fun a => a.1.1) ha').symm.trans (congrArg
      (fun f : K ⟶ nerve (C' × CommAlgCat.{u} k) => (nerveEquiv (f.app _ v)).1)
        (OutputReading.elements_π h'))
  have h₂ : (Functor.Elements.precomp (operationOver k T) (heckeTupleFunctor X)).obj a =
      (Functor.Elements.precomp (operationOver k T') (heckeTupleFunctor X)).obj a' := by
    rw [← ha, ← ha']
    exact congrArg (fun f : K ⟶ nerve (heckeTupleFunctor X).Elements => nerveEquiv (f.app _ v))
      ((OutputReading.elements_precomp h).trans (OutputReading.elements_precomp h').symm)
  have key : (readElements α).obj a = (readElements α').obj a' := by
    obtain ⟨⟨p, R⟩, ⟨x⟩⟩ := a
    obtain ⟨⟨p', R'⟩, ⟨x'⟩⟩ := a'
    obtain rfl : R = R' := congrArg (fun e : (heckeTupleFunctor X).Elements => e.1.2) h₂
    obtain rfl : p = _ := h₁
    obtain rfl : p' = _ := h₁'
    exact congrArg (Sigma.mk R) (hα v R x x' fun i i' hi => point_eq_of_element_eq h₂ hi)
  let at_v (f : K ⟶ nerve F.Elements) : F.Elements := nerveEquiv (f.app _ v)
  exact (congrArg at_v (readDeRham_elements α h)).trans ((congrArg (readElements α).obj ha).trans
    (key.trans ((congrArg (readElements α').obj ha').symm.trans
      (congrArg at_v (readDeRham_elements α' h')).symm)))

variable {ι κ : Type u} {m : OutputMarks T κ} {m' : OutputMarks T' ι} (u : ι → κ)
  (hm : ∀ (v : K _⦋0⦌) i, (m.mark (nerveEquiv (c.app _ v)) (u i)).val =
    (m'.mark (nerveEquiv (c'.app _ v)) i).val)

include hm in
/-- **Marks among marks.** -/
theorem markedTuple_tuplesDiagonal :
    markedTuple h m ≫ Prestack.Hom.points (tuplesDiagonal X u) = markedTuple h' m' := by
  let δ : marks (Prestack.algebraPoints X) κ ⟶ marks (Prestack.algebraPoints X) ι :=
    { app _ := ↾fun x => x ∘ u }
  have e : (tuplesMarks X κ).inv ≫ tuplesDiagonal X u =
      (functorDeRham k).map δ ≫ (tuplesMarks X ι).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact tuplesDiagonal_tuplesMarks X u
  refine (Category.assoc _ _ _).trans ((congrArg (readDeRham _ h ≫ ·)
    (congrArg Prestack.Hom.points e)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Prestack.Hom.points (tuplesMarks X ι).inv) ?_)))
  refine (readDeRham_map _ h δ).trans (readDeRham_congr h h' fun v R x x' hx => ?_)
  exact funext fun i => hx _ _ (hm v i)

include hm in
/-- **The entries with marks**, if all entries are marked. -/
theorem markedTuple_tupleMarked [Finite κ] [Nonempty κ] (hT : KeepsAllLabels T')
    (hs : ∀ v : K _⦋0⦌, Function.Surjective (m.mark (nerveEquiv (c.app _ v)))) :
    markedTuple h m ≫ Prestack.Hom.points (tupleMarked X u) = markedSubset h' m' hT := by
  have e : (tuplesMarks X κ).inv ≫ tupleMarked X u = (functorDeRham k).map (marksRange X u) :=
    (Iso.inv_comp_eq _).2 rfl
  refine (Category.assoc _ _ _).trans ((congrArg (readDeRham _ h ≫ ·)
    (congrArg Prestack.Hom.points e)).trans ?_)
  refine (readDeRham_map _ h _).trans (readDeRham_congr h h' fun v R x x' hx => ?_)
  have e₁ : T.obj (nerveEquiv (c.app _ v)) = T'.obj (nerveEquiv (c'.app _ v)) :=
    congrArg (fun f : K ⟶ nerve HeckeOperation => nerveEquiv (f.app _ v)) (h.trans h'.symm)
  have e₂ := congrArg (fun ρ => (outputSlot ρ).labels) e₁
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (funext fun i => hx _ _ (hm v i)))
  refine ((hs v).range_comp x.1).trans ((congrArg Set.range (funext fun i => ?_)).trans
    ((finCongr e₂).surjective.range_comp x'.1))
  exact hx i (Fin.cast e₂ i) rfl

section Systems

variable {W : Prestack k} {P P' : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}

/-- The algebras of the tuples of spectral points. -/
theorem dgPointTuples_algebras : (P ≫ dgPointTuples X W) ≫ heckeTuples.toAlgebras X =
    (P ≫ pullback.snd _ _) ≫ toAnimated k := by
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (P ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans pullback.condition

variable (hP : HasModuleOutput (P ≫ dgPointTuples X W))
  (hP' : HasModuleOutput (P' ≫ dgPointTuples X W)) (e : P = P')
  (a : c ≫ nerveMap T = (P ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _)
  (a' : c' ≫ nerveMap T' = (P' ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _)

variable (m) in
/-- **The local systems with the tuples of marks** of spectral points with module output. -/
def markedSystems : K ⟶ Prestack.dgPoints (localSystemsWithTuples X W κ) :=
  moduleWith (Z := tuplesDeRham X κ) P hP (markedTuple a m)
    ((markedTuple_proj a m).trans dgPointTuples_algebras)

variable (m) in
/-- They are natural in the family. -/
theorem comp_markedSystems {M : SSet.{u + 1}} (d : M ⟶ K)
    {P' : M ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)} (e : d ≫ P = P')
    (hP' : HasModuleOutput (P' ≫ dgPointTuples X W))
    (a' : (d ≫ c) ≫ nerveMap T = (P' ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _) :
    d ≫ markedSystems m hP a = markedSystems m hP' a' := by
  subst e
  have key : ∀ {q : M ⟶ (heckeTuples X).left} (_ : d ≫ P ≫ dgPointTuples X W = q)
      (h' : (d ≫ c) ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _),
      d ≫ markedTuple a m = markedTuple h' m := by
    rintro _ rfl h'
    exact comp_markedTuple a m d h'
  have e := key (Category.assoc _ _ _).symm a'
  refine (comp_moduleWith P hP _ _ d hP' ?_).trans (moduleWith_congr _ _ _ _ rfl e)
  rw [e]
  exact (markedTuple_proj _ m).trans dgPointTuples_algebras

variable (m) in
/-- So are those with sets of entries and marks. -/
theorem comp_moduleWith_markedSubset {M : SSet.{u + 1}} (hT : KeepsAllLabels T) (d : M ⟶ K)
    {P' : M ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)} (e : d ≫ P = P')
    (hP' : HasModuleOutput (P' ≫ dgPointTuples X W))
    (a' : (d ≫ c) ≫ nerveMap T = (P' ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _) :
    d ≫ moduleWith P hP (markedSubset a m hT)
        ((markedSubset_proj a m hT).trans dgPointTuples_algebras) =
      moduleWith P' hP' (markedSubset a' m hT)
        ((markedSubset_proj a' m hT).trans dgPointTuples_algebras) := by
  subst e
  have key : ∀ {q : M ⟶ (heckeTuples X).left} (_ : d ≫ P ≫ dgPointTuples X W = q)
      (h' : (d ≫ c) ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _),
      d ≫ markedSubset a m hT = markedSubset h' m hT := by
    rintro _ rfl h'
    exact comp_markedSubset a m hT d h'
  have e := key (Category.assoc _ _ _).symm a'
  refine (comp_moduleWith P hP _ _ d hP' ?_).trans (moduleWith_congr _ _ _ _ rfl e)
  rw [e]
  exact (markedSubset_proj _ m hT).trans dgPointTuples_algebras

/-- The maps of local systems with tuples are those of the tuples. -/
private theorem tupleChange_eq (W : Prestack k) :
    tupleChange X W u = Prestack.prod.map (𝟙 (localSystems X W)) (tuplesDiagonal X u) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (pullback.lift_fst _ _ _).trans
      ((Category.comp_id _).symm.trans (pullback.lift_fst _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

include e hm in
/-- **Marks among marks**, with the local systems. -/
theorem markedSystems_tupleChange :
    markedSystems m hP a ≫ Prestack.dgPointsMap (tupleChange X W u) = markedSystems m' hP' a' := by
  subst e
  have e := markedTuple_tuplesDiagonal a a' u hm
  rw [tupleChange_eq]
  refine (moduleWith_map P hP _ _ (tuplesDiagonal X u) ?_).trans (moduleWith_congr _ _ _ _ rfl e)
  rw [e]
  exact (markedTuple_proj a' m').trans dgPointTuples_algebras

omit hm u in
include e in
/-- The same marks over other operations. -/
theorem markedSystems_congr {m' : OutputMarks T' κ} (hm : ∀ (v : K _⦋0⦌) i,
    (m.mark (nerveEquiv (c.app _ v)) i).val = (m'.mark (nerveEquiv (c'.app _ v)) i).val) :
    markedSystems m hP a = markedSystems m' hP' a' := by
  have h := markedSystems_tupleChange id hm hP hP' e a a'
  rwa [tupleChange_id, Prestack.dgPointsMap_id, Category.comp_id] at h

variable [Finite κ] [Nonempty κ]

/-- The maps to the local systems with finite subsets are those of the tuples. -/
private theorem withTuplesMarked_eq (W : Prestack k) :
    withTuplesMarked X W u = Prestack.prod.map (𝟙 (localSystems X W)) (tupleMarked X u) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (pullback.lift_fst _ _ _).trans
      ((Category.comp_id _).symm.trans (pullback.lift_fst _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

include e hm in
/-- **The entries with marks**, with the local systems, if all entries are marked. -/
theorem markedSystems_withTuplesMarked (hT : KeepsAllLabels T')
    (hs : ∀ v : K _⦋0⦌, Function.Surjective (m.mark (nerveEquiv (c.app _ v)))) :
    markedSystems m hP a ≫ Prestack.dgPointsMap (withTuplesMarked X W u) =
      moduleWith P' hP' (markedSubset a' m' hT)
        ((markedSubset_proj a' m' hT).trans dgPointTuples_algebras) := by
  subst e
  have e := markedTuple_tupleMarked a a' u hm hT hs
  rw [withTuplesMarked_eq]
  refine (moduleWith_map P hP _ _ (tupleMarked X u) ?_).trans (moduleWith_congr _ _ _ _ rfl e)
  rw [e]
  exact (markedSubset_proj a' m' hT).trans dgPointTuples_algebras

end Systems

end SatakeTheory

end
