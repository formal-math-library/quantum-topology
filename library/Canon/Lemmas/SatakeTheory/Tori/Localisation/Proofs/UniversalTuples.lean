import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FirstVertexLocality
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleSubsets
import Canon.Lemmas.SatakeTheory.Tori.Localisation.TupleDiagram

/-!
# Tuples with given entries and marks

The enumerations of a finite subset of points of a curve are universal among the tuples with these
entries, also with marks: other tuples are their composites with unique surjections of the labels.
So the local systems with a tuple, for a diagram of modules with all finite sets of labels with
marks, have a universal one over each local system with a finite subset and marks.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2.

## Main results

* `SatakeTheory.exists_universal_marked`: the universal tuple.
* `SatakeTheory.isDiscreteLeftFibration_withTuplesMarked`: tuples lift uniquely.
* `SatakeTheory.exists_isInitial_fibrePoints_toMarked`: the universal local system with a tuple.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement LanglandsSpectral CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {ι : Type u}

/-- **The enumeration of a finite subset is universal** among the tuples with given set of entries
and marks. -/
theorem exists_universal_marked (z : (markedRan X ι).points _⦋0⦌) :
    ∃ (c : ℕ) (μ : ι → ULift.{u} (Fin (c + 1)))
      (s : (tuplesDeRham X (ULift.{u} (Fin (c + 1)))).points _⦋0⦌),
      (Prestack.Hom.points (tupleMarked X μ)).app _ s = z ∧
      ∀ (κ : Type u) [Finite κ] [Nonempty κ] (u : ι → κ) (t : (tuplesDeRham X κ).points _⦋0⦌),
        (Prestack.Hom.points (tupleMarked X u)).app _ t = z →
        ∃ f : κ → ULift.{u} (Fin (c + 1)), Function.Surjective f ∧ f ∘ u = μ ∧
          ∀ f', (Prestack.Hom.points (tuplesDiagonal X f')).app _ s = t ↔ f' = f := by
  obtain ⟨⟨n, A⟩, hA⟩ := z
  obtain ⟨⟨R, ⟨⟨U, μ⟩, hμ⟩⟩, rfl⟩ := nerveEquiv.symm.surjective n
  have : Finite U.1 := U.2.1
  have : Nonempty U.1 := U.2.2.to_subtype
  obtain ⟨c, ⟨e⟩⟩ : ∃ c, Nonempty (U.1 ≃ Fin (c + 1)) := by
    obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin U.1
    cases c with
    | zero => exact (e (Classical.arbitrary _)).elim0
    | succ c => exact ⟨c, ⟨e⟩⟩
  have hbij : ∀ κ : Type u, Function.Bijective ((tupleToMarks X κ).app (op ⦋0⦌)) := fun κ => by
    have : IsIso (tupleToMarks X κ) := isIso_elementsToDeRham (tupleMarks X κ).hom
    exact (isIso_iff_bijective _).1 inferInstance
  let z : ((functorDeRham k).obj (marks (Prestack.algebraPoints X)
      (ULift.{u} (Fin (c + 1))))).points _⦋0⦌ :=
    ⟨(nerveEquiv.symm ⟨R, fun i => (e.symm i.down).1⟩, A), hA⟩
  obtain ⟨s, hs⟩ := (hbij _).2 z
  refine ⟨c, fun i => ⟨e ⟨μ i, hμ ⟨i, rfl⟩⟩⟩, s, ?_, fun κ _ _ u t ht => ?_⟩
  · refine (congrArg ((Prestack.Hom.points ((functorDeRham k).map (marksRange X _))).app _)
      hs).trans (Subtype.ext (Prod.ext ?_ rfl))
    refine ComposableArrows.ext₀ (congrArg (Sigma.mk R)
      (Subtype.ext (Prod.ext (Subtype.ext ?_) (funext fun i => ?_))))
    · exact ((Equiv.ulift.trans e.symm).surjective.range_comp Subtype.val).trans Subtype.range_coe
    · exact congrArg Subtype.val (e.symm_apply_apply _)
  obtain ⟨R', x, hx⟩ := exists_functorDeRham_vertex ((tupleToMarks X _).app _ t)
  have h₁ := congrArg (fun w : (markedRan X ι).points _⦋0⦌ => nerveEquiv w.1.1) ht
  have h₁' : (⟨R', (marksRange X u).app R' x⟩ :
      ((subsetsWithMarks (Prestack.algebraPoints X) ι).toFunctor).Elements) =
        ⟨R, ⟨⟨U, μ⟩, hμ⟩⟩ := by
    refine Eq.trans ?_ (h₁.trans (Equiv.apply_symm_apply _ _))
    exact (congrArg (CategoryOfElements.map (marksRange X u)).obj hx).symm.trans rfl
  obtain ⟨rfl, hU⟩ := Sigma.mk.inj h₁'
  have hU' : Set.range x = U.1 := congrArg (fun p => p.1.1.1) (eq_of_heq hU)
  have hu : x ∘ u = μ := congrArg (fun p => p.1.2) (eq_of_heq hU)
  have hA' : ((tupleToMarks X _).app _ t).1.2 = A :=
    congrArg (fun w : (markedRan X ι).points _⦋0⦌ => w.1.2) ht
  -- the diagonal of a map of labels composes the tuple with it
  have hdiag : ∀ φ : κ → ULift.{u} (Fin (c + 1)), ((tupleToMarks X _).app _
      ((Prestack.Hom.points (tuplesDiagonal X φ)).app _ s)).1 =
        (nerveEquiv.symm ⟨R', fun i => (e.symm (φ i).down).1⟩, A) := fun φ => by
    let δ : marks (Prestack.algebraPoints X) (ULift.{u} (Fin (c + 1))) ⟶
        marks (Prestack.algebraPoints X) κ :=
      { app _ := ↾fun y => y ∘ φ }
    have h := elementsToDeRham_naturality (tupleMarks X (ULift.{u} (Fin (c + 1)))).hom
      (tupleMarks X _).hom (tupleDiagonal X φ) δ rfl
    refine congrArg Subtype.val ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg CommaMorphism.left h) (op ⦋0⦌)) s).trans
        (congrArg ((Prestack.Hom.points ((functorDeRham k).map δ)).app _) hs)) |>.trans ?_
    exact Prod.ext (ComposableArrows.ext₀ rfl) rfl
  refine ⟨fun i => ⟨e ⟨x i, hU' ▸ Set.mem_range_self i⟩⟩, fun y => ?_, funext fun i =>
    congrArg (fun a => ULift.up (e a)) (Subtype.ext (congrFun hu i)), fun f' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hU'.ge (e.symm y.down).2
    exact ⟨i, ULift.ext _ _ ((congrArg e (Subtype.ext hi)).trans (e.apply_symm_apply _))⟩
  · have e₁ := (hdiag f').symm.trans (congrArg (fun w => ((tupleToMarks X _).app _ w).1) h)
    have e₂ := ((nerveEquiv.apply_symm_apply _).symm.trans
      (congrArg (fun w => nerveEquiv (Prod.fst w)) e₁)).trans hx
    refine funext fun i => ULift.ext _ _ ((e.symm_apply_eq).1 (Subtype.ext ?_))
    exact congrFun (eq_of_heq (Sigma.mk.inj e₂).2) i
  · rintro rfl
    refine (hbij _).1 (Subtype.ext ((hdiag _).trans (Prod.ext ((nerveEquiv.symm_apply_eq).2
      (Eq.trans (congrArg (Sigma.mk R') (funext fun i => ?_)) hx.symm)) hA'.symm)))
    exact congrArg Subtype.val (e.symm_apply_apply _)

section Discrete

variable (W : Prestack k) {κ : Type u} [Finite κ] [Nonempty κ] (u : ι → κ)

/-- The tuple of a dg point. -/
abbrev dgPointEntries (κ : Type u) :
    (Prestack.dgPoints (localSystemsWithTuples X W κ) : SSet.{u + 1}) ⟶ (tuplesDeRham X κ).points :=
  ((Prestack.dgPoints (localSystemsWithTuples X W κ)).ι ≫ fst _ _) ≫
    Prestack.Hom.points (withTuplesTuple X W κ)

/-- The finite subset with its marks of a dg point. -/
abbrev dgPointMarks (ι : Type u) :
    (Prestack.dgPoints (Prestack.prod (localSystems X W) (markedRan X ι)) : SSet.{u + 1}) ⟶
      (markedRan X ι).points :=
  ((Prestack.dgPoints (Prestack.prod (localSystems X W) (markedRan X ι))).ι ≫ fst _ _) ≫
    Prestack.Hom.points (Prestack.prod.snd (localSystems X W) (markedRan X ι))

/-- The dg points with a tuple are the tuples with given entries and marks. -/
private theorem isPullback_dgPointEntries :
    IsPullback (dgPointEntries X W κ) (Prestack.dgPointsMap (withTuplesMarked X W u))
      (Prestack.Hom.points (tupleMarked X u)) (dgPointMarks X W ι) :=
  (Prestack.isPullback_dgPointsMap (withTuplesMarked X W u)).paste_horiz
    (isPullback_withTuplesMarked X W u).flip

/-- The dg points with a tuple have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_withTuplesMarked :
    IsDiscreteLeftFibration (Prestack.dgPointsMap (withTuplesMarked X W u)) :=
  ((Prestack.isDiscreteLeftFibration_functorDeRham _).of_comp
    ((congrArg IsDiscreteLeftFibration (Prestack.Hom.points_proj (tupleMarked X u))).mpr
      (isDiscreteLeftFibration_nerveElements _ _))).of_isPullback (isPullback_dgPointEntries X W u)

/-- The tuples of the dg points change along diagonals. -/
private theorem dgPointsMap_tupleChange_entries {κ κ' : Type u} (φ : κ → κ') :
    Prestack.dgPointsMap (tupleChange X W φ) ≫ dgPointEntries X W κ =
      dgPointEntries X W κ' ≫ Prestack.Hom.points (tuplesDiagonal X φ) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Prestack.isPullback_dgPointsMap (tupleChange X W φ)).w.symm).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm)

end Discrete

section Universal

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {D : Type (u + 1)} [Category.{0} D] {g : D ⥤ HeckeActionOperad.{u + 1}} {ι : Type u}
  (m : ModuleMarks g ι) [∀ d, NeZero (g.obj d).size]
  (hg : ∀ {d d' : D} (f : d ⟶ d'), Function.Surjective (labelMap g f))

/-- **The points over each local system with a finite subset and marks have a universal one**, if
the modules have all finite sets of labels with marks and all surjections. -/
theorem exists_isInitial_fibrePoints_toMarked
    (hD : ∀ (c : ℕ) (μ : ι → ULift.{u} (Fin (c + 1))),
      ∃ (d₀ : D) (e : TupleLabels g d₀ ≃ ULift.{u} (Fin (c + 1))), e ∘ m.label d₀ = μ ∧
        ∀ (d : D) (f : TupleLabels g d → TupleLabels g d₀), Function.Surjective f →
          f ∘ m.label d = m.label d₀ → ∃! φ : d ⟶ d₀, labelMap g φ = f)
    (y : (Prestack.dgPoints (Prestack.prod (localSystems X W) (markedRan X ι)) :
      SSet.{u + 1}) _⦋0⦌) :
    ∃ i : (fibrePoints (m.toMarked X W hg) y).Elements, Nonempty (IsInitial i) := by
  obtain ⟨c, μ, s, hs, huniq⟩ := exists_universal_marked X ((dgPointMarks X W ι).app _ y)
  obtain ⟨d₀, e, rfl, hD⟩ := hD c μ
  let s₀ : (tuplesDeRham X (TupleLabels g d₀)).points _⦋0⦌ :=
    (Prestack.Hom.points (tuplesDiagonal X e)).app _ s
  have hs₀ : (Prestack.Hom.points (tupleMarked X (m.label d₀))).app _ s₀ =
      (dgPointMarks X W ι).app _ y := by
    refine Eq.trans ?_ hs
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points
      (tuplesDiagonal_tupleMarked X (m.label d₀) e.surjective)) (op ⦋0⦌)) s
  have h : ∀ d : D, _ := fun d => (Types.isPullback_iff _ _ _ _).1
    ((isPullback_dgPointEntries X W (m.label d)).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
  obtain ⟨x₀, hx₀, hx₀'⟩ := (h d₀).2.2 s₀ y hs₀
  let i : (fibrePoints (m.toMarked X W hg) y).Elements :=
    ⟨op (ULiftHom.objUp d₀), ⟨x₀, hx₀'⟩⟩
  have key : ∀ j : (fibrePoints (m.toMarked X W hg) y).Elements,
      ∃! f : op (ULiftHom.objUp d₀) ⟶ j.1,
        (fibrePoints (m.toMarked X W hg) y).map f i.2 = j.2 := by
    rintro ⟨⟨d⟩, x, hx⟩
    let d' : D := ULiftHom.objDown d
    obtain ⟨f, hf, hfm, hfd⟩ := huniq (TupleLabels g d') (m.label d')
      ((dgPointEntries X W _).app _ x) ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (isPullback_dgPointEntries X W (m.label d')).w (op ⦋0⦌)) x).trans
          (congrArg ((dgPointMarks X W ι).app (op ⦋0⦌)) hx :))
    obtain ⟨φ, hφ, hφu⟩ := hD d' (e.symm ∘ f) (e.symm.surjective.comp hf) (by
      rw [Function.comp_assoc, hfm, ← Function.comp_assoc, e.symm_comp_self, Function.id_comp])
    have tuple : ∀ φ : d' ⟶ d₀, (dgPointEntries X W _).app (op ⦋0⦌)
        ((Prestack.dgPointsMap (tupleChange X W (labelMap g φ))).app _ x₀) =
          (Prestack.Hom.points (tuplesDiagonal X (e ∘ labelMap g φ))).app _ s := fun φ =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (dgPointsMap_tupleChange_entries X W (labelMap g φ)) (op ⦋0⦌)) x₀).trans
        ((congrArg ((Prestack.Hom.points (tuplesDiagonal X (labelMap g φ))).app (op ⦋0⦌))
          hx₀ :).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg
            Prestack.Hom.points (tuplesDiagonal_comp X (labelMap g φ) e)) (op ⦋0⦌)) s).symm)
    refine ⟨Quiver.Hom.op (X := d) (Y := ULiftHom.objUp d₀) ⟨φ⟩,
      Subtype.ext ((h d').2.1 _ _ ⟨(tuple φ).trans ((hfd _).2 ?_), ?_⟩), fun f' hf' => ?_⟩
    · rw [hφ, ← Function.comp_assoc, e.self_comp_symm, Function.id_comp]
    · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app ((m.toMarked X W hg).naturality
        (Quiver.Hom.op (X := d) (Y := ULiftHom.objUp d₀) ⟨φ⟩)) _) x₀).trans hx₀').trans hx.symm
    · let φ' : d' ⟶ d₀ := ULiftHom.down.map f'.unop
      have e₁ : e ∘ labelMap g φ' = f := (hfd _).1 ((tuple φ').symm.trans
        (congrArg ((dgPointEntries X W _).app _) (congrArg Subtype.val hf')))
      have e₂ : φ' = φ := hφu φ' (by
        rw [← e₁, ← Function.comp_assoc, e.symm_comp_self, Function.id_comp])
      exact Quiver.Hom.unop_inj (ULift.ext _ _ e₂)
  refine ⟨i, ⟨IsInitial.ofUniqueHom (fun j => ⟨(key j).exists.choose, (key j).exists.choose_spec⟩)
    fun j m => CategoryOfElements.ext _ _ _ ?_⟩⟩
  exact (key j).unique m.2 (key j).exists.choose_spec

end Universal

end SatakeTheory

end
