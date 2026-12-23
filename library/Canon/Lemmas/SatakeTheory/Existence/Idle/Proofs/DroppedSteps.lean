import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedEquivalences
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingSteps
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.InsertedRoots
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadLocus
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.StepSigns
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SignedLocus
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.DroppedUnits
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.PointCrystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata

/-!
# Steps that may be dropped

A step is attached to a colour of Hecke kind.  Sheaves on the chains over the two steps that are
supported where the attached step is idle are seen on the chains with one step.  So attaching a
value that is the unit there gives a half-twisted sheaf back.

## Main results

* `SatakeTheory.map_attachedSign`, `SatakeTheory.bijective_map_attachedStep`,
  `SatakeTheory.exists_attachedStep_hom`: the chains with the attached step idle.
* `SatakeTheory.bijective_map_insertedStep`: maps between crystals.
* `SatakeTheory.exists_dropUnit`: units can be dropped.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  MonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  Simplicial FactorisationOperad SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open LanglandsStatement.FactorisationOperation
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory

section Steps

variable {Y Z : FactorisationOperad.{u + 1}} {g h : Y ⟶ Z} {s : Fin Z.index.card}
  {a : Fin Y.index.card} {hg : ∀ x ∈ heckeInputs ⟨Y, Z, g, s⟩, x = a}
  {hl : ∀ j, Reaches ⟨Y, Z, g, s⟩ a j → Reaches ⟨Y, Z, h, s⟩ a j}

/-- The lifts of a node are read as one when the maps move the labels and the step equally. -/
theorem node_lift_stepReading {σ : FactorisationOperation.{u + 1}}
    {f : (⟨Y, Z, h, s⟩ : FactorisationOperation.{u + 1}) ⟶ σ}
    {o : (⟨Y, Z, g, s⟩ : FactorisationOperation.{u + 1}) ⟶ σ}
    (hfo : ∀ j, labelMap f j = labelMap o j) {a' : Fin σ.src.index.card}
    (hf : f.pre.index a = some a') (ho : o.pre.index a = some a')
    (ha' : σ.hom.index a' = some σ.root) (n : ChainNode σ) :
    (stepReading hg hl).node (n.lift f) = n.lift o := by
  have e : labelMap f = labelMap o := funext hfo
  refine ChainNode.ext (congrArg (· '' n.support) e) (congrArg (· '' n.punctured) e)
    (Set.ext fun x => ?_)
  by_cases hxg : x ∈ heckeInputs ⟨Y, Z, g, s⟩
  · obtain rfl := hg x hxg
    exact ((and_iff_left hxg).trans (mem_lift_inputs_iff (f := f) hxg.1 hf ha')).trans
      (mem_lift_inputs_iff (f := o) hxg.1 ho ha').symm
  · exact iff_of_false (fun h => hxg h.2) fun h => hxg ((n.lift o).inputs_subset h)

end Steps

variable {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true) (j : c.Label)
  (p : Equiv.Perm (Fin 2))

/-- The attached step is before or after the other. -/
theorem precedes_attachStep :
    (otherOperation (forgetOperation c) (attachStep hc j p)).Precedes
        (keptStep (single c) (0 : Fin 1)) (newStep (single c)) ∨
      (otherOperation (forgetOperation c) (attachStep hc j p)).Precedes (newStep (single c))
        (keptStep (single c) (0 : Fin 1)) := by
  rcases lt_or_gt_of_ne (p.injective.ne (show (0 : Fin 2) ≠ 1 by decide)) with h | h
  · exact Or.inr ⟨j, ⟨rfl, rfl, (0 : Fin 1), c.cluster.refl _⟩, ⟨hc, rfl, j, c.cluster.refl _⟩, h⟩
  · exact Or.inl ⟨j, ⟨hc, rfl, j, c.cluster.refl _⟩, ⟨rfl, rfl, (0 : Fin 1), c.cluster.refl _⟩, h⟩

include hc j in
/-- The operation that forgets an added step has one run. -/
theorem existsUnique_rootSet_forgetOperation :
    ∃ E : RootSet (forgetOperation c), ∀ E', E' = E :=
  ⟨inputRun (x := keptStep (single c) (0 : Fin 1)) ⟨hc,
    (sends_forgetStep (X := single c) (0 : Fin 1) j).choose⟩, fun _ =>
    eq_of_one_input (fun _ hx _ hy => (eq_keptStep hx.2).trans (eq_keptStep hy.2).symm) _ _⟩

theorem injective_newStep_keptStep (r : Fin (single c).index.card) :
    Function.Injective ![newStep (single c), keptStep (single c) r] :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h =>
    (Fin.succ_ne_zero r h.symm).elim⟩, Fin.forall_fin_two.2 ⟨fun h => (Fin.succ_ne_zero r h).elim,
      fun _ => rfl⟩⟩

/-- The inputs of an operator that attaches a step are the two steps. -/
theorem attachStep_eq_some_iff (r : Fin (single c).index.card) (a) :
    InfinityCat.positionMap FactorisationOperad.toFinPtd (attachStep hc j p) a = some r ↔
      a ∈ Set.range ![newStep (single c), keptStep (single c) r] :=
  ⟨fun _ => Fin.cases ⟨0, rfl⟩
    (fun b => ⟨1, congrArg Fin.succ (Subsingleton.elim (α := Fin 1) r b)⟩) a,
    fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ r)⟩

/-- Forgetting a step added to a colour is the restriction to the colour. -/
theorem forgetStep_single (c : FactorisationColour.{u + 1}) : forgetStep (single c) =
    SatakeTheory.positionMap (addStep (single c)) (keptStep (single c) (0 : Fin 1)) :=
  (Category.comp_id _).symm.trans ((congrArg (forgetStep (single c) ≫ ·)
    (positionMap_single c)).symm.trans (forgetStep_positionMap (single c) (0 : Fin 1)))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  (hH : HopfAlgebra.IsReductive k H)
  {hc : c.isHecke = true} {j : c.Label} {p : Equiv.Perm (Fin 2)}
  (J : StepInsertion hL (follows_attachStep_output hc j p) (follows_attachStep_input hc j p))

variable (hL hc j p) in
/-- The chains with the attached step idle. -/
abbrev idleLocus :
    Set (localFibre hL (otherOperation (forgetOperation c) (attachStep hc j p))).obj :=
  agreeing hL {q | (attachReading hc j p).inputs q.1 = (attachReading hc j p).inputs q.2}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The attached step is idle when it is so as the step of a chain. -/
theorem mem_idleLocus
    {w : (localFibre hL (otherOperation (forgetOperation c) (attachStep hc j p))).obj}
    (hw : (localTransport hL (toInputIdentity (f := attachStep hc j p) (r := newStep (single c))
      rfl)).obj w ∈ agreeing hL Set.univ) : w ∈ idleLocus hL hc j p := fun _ hq =>
  have hk : keptStep (single c) (0 : Fin 1) ∈ heckeInputs (forgetOperation c) :=
    ⟨hc, (sends_forgetStep (X := single c) (0 : Fin 1) j).choose⟩
  cutsExtend_of_transport hL (precedes_attachStep hc j p)
    (Fin.cases (fun _ => Or.inr rfl) fun _ _ =>
      Or.inl (congrArg Fin.succ (Subsingleton.elim (α := Fin 1) _ _)))
    (D := inputRun (x := newStep (single c)) ⟨rfl, rfl⟩) rfl
    (exists_isComap_toInputIdentity (f := attachStep hc j p) rfl rfl) hw
    ((and_iff_left hk).symm.trans ((Set.ext_iff.1 hq _).trans (and_iff_left hk)))

include hH

/-- The sign of the first root is the sign at the attached step. -/
theorem map_attachedSign (z : (rootPairs hL (forgetOperation c)).obj) :
    J.functor.map ((firstSign hL (a := keptStep (single c) (0 : Fin 1)) hc).1.app z) =
      (inputCentre (ρ := otherOperation (forgetOperation c) (attachStep hc j p)) hL
        (a := newStep (single c)) rfl).1.app (J.functor.obj z) := by
  have h := inputCentre_eq_one (hL := hL) (Y := addStep (single c)) (b := newStep (single c))
    (r := keptStep (single c) (0 : Fin 1)) rfl (Fin.succ_ne_zero _).symm
  exact J.map_firstSign hH (isStepSpan_attachStep hc j p) _ (b := (0 : Fin 1)) hc
    (sends_forgetStep (X := single c) (0 : Fin 1) j).choose rfl rfl (d := newStep (single c))
      rfl rfl h z

/-- The chains with two roots are those with the attached step idle. -/
theorem bijective_map_attachedStep (z z' : (rootPairs hL (forgetOperation c)).obj) :
    Function.Bijective (J.functor.map : (z ⟶ z') → _) :=
  J.bijective_map hH (isStepSpan_attachStep hc j p) (existsUnique_rootSet_forgetOperation hc j)
    (fun m => ⟨_, node_attachBack hc j p m⟩) z z'

/-- They reach the chains with the attached step idle. -/
theorem exists_attachedStep_hom
    {w : (localFibre hL (otherOperation (forgetOperation c) (attachStep hc j p))).obj}
    (hw : w ∈ idleLocus hL hc j p) : ∃ z, Nonempty (J.functor.obj z ⟶ w) := by
  have hk := (sends_forgetStep (X := single c) (0 : Fin 1) j).choose
  refine J.exists_hom hH (existsUnique_rootSet_forgetOperation hc j) (isStepSpan_attachStep hc j p)
    (fun n => ?_) (fun n => ?_) (attachBack hc j p) (node_attachBack hc j p) hw
  · exact (node_lift_stepReading (f := toOutputIdentity (0 : Fin 1) (attachStep hc j p))
      (o := toOutputIdentity (0 : Fin 1) (forgetStep (single c))) (fun _ => rfl)
        (a' := (0 : Fin 1)) rfl hk rfl n).ge
  · exact (node_lift_stepReading (f := toInputIdentity (f := attachStep hc j p)
      (r := keptStep (single c) (0 : Fin 1)) rfl) (o := toInputIdentity hk)
        (fun i => (sends_forgetStep (X := single c) (0 : Fin 1) i).choose_spec.symm)
          (a' := keptStep (single c) (0 : Fin 1)) rfl rfl rfl n).ge

/-- **Maps from a crystal supported on the chains with the attached step idle** are seen on the
chains with a step inserted, when the sign at this step negates both crystals. -/
theorem bijective_map_insertedStep
    {M N : HoCrystals (localFibre hL (otherOperation (forgetOperation c) (attachStep hc j p)))}
    (hM₀ : M.as.as ∈ zeroCrystals _ (avoiding _ (idleLocus hL hc j p)))
    (hM : negatedCrystals (ClassicalPrestack.hoCentre _
      (inputCentre (ρ := otherOperation (forgetOperation c) (attachStep hc j p)) hL
        (a := newStep (single c)) rfl)) M)
    (hN : negatedCrystals (ClassicalPrestack.hoCentre _
      (inputCentre (ρ := otherOperation (forgetOperation c) (attachStep hc j p)) hL
        (a := newStep (single c)) rfl)) N) :
    Function.Bijective ((hoPullback (insertedStep J)).map : (M ⟶ N) → _) :=
  have : Subsingleton (RootSet (forgetOperation c)) :=
    (existsUnique_rootSet_forgetOperation hc j).elim fun _ h =>
      ⟨fun E E' => (h E).trans (h E').symm⟩
  (isSignCover_twice hH hL (a := keptStep (single c) (0 : Fin 1)) hc
    (sends_forgetStep (X := single c) (0 : Fin 1) j).choose).bijective_map_cutOut
      (cutOut_agreeing hL _) J.functor (J.mem_agreeing fun _ => rfl)
        (bijective_map_attachedStep hH J) (fun _ => exists_attachedStep_hom hH J)
          (δ := fun _ => inputCentre hL _) (fun _ => map_attachedSign hH J) hM₀ (fun _ => hM)
            fun _ => hN

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]

include J in
/-- **A value that is the unit can be dropped** after half-twisted sheaves over a colour. -/
theorem exists_dropUnit (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {D : Type*} [Category* D] [MonoidalCategory D]
    {F : OneLabelFunctor D (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))} {V : D} (hV : halfTwisted k H X (F.toFunctor.obj V))
    (hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))))
    (hz : ∀ A, (∃ α : (fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (addStep (single c))).obj (hoObj A) ⟶ F.toFunctor.obj V,
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (addedStep (single c)) α) →
      ZeroOver (avoiding _ (agreeing hL Set.univ))
      (hoObj ((colourCrystal hL hH (addStep (single c)) (newStep (single c))).app _ A)))
    (hu : ∀ A, (∃ α : (fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (addStep (single c))).obj (hoObj A) ⟶ F.toFunctor.obj V,
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (addedStep (single c)) α) →
      IsUnitVertex (Prestack.qcohProj (localFibre hL (forgetOperation c)).deRham)
      ((pointCrystal hL (addStep (single c)) (newStep (single c)) ≫
        dmodPullback (localTransport hL (toInputIdentity (f := attachStep hc j p)
          (r := newStep (single c)) rfl)) ≫ dmodPullback (insertedStep J)).app _ A).1) :
    ∃ u : ∀ N, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).obj N = single c → halfTwisted k H X N →
        (F.add hP N V ⟶ N),
      (∀ N hN h, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (attachStep hc j p)
          (u N hN h)) ∧
        ∀ N N' hN hN' h h' (f : N ⟶ N'), (indexFunctor (sheafFamily.proj
          (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))).IsHomLift
          (𝟙 (single c)) f → F.addMap hP f (𝟙 V) ≫ u N' hN' h' = u N hN h ≫ f := by
  let r : Fin (single c).index.card := (0 : Fin 1)
  have hr (r') : r' = r := Subsingleton.elim (α := Fin 1) _ _
  have hf := forgetStep_single c
  have hφ (a) : InfinityCat.positionMap FactorisationOperad.toFinPtd (forgetStep (single c)) a =
      some r ↔ a = keptStep (single c) r :=
    hf ▸ index_positionMap (Y := addStep (single c)) (c := (0 : Fin 1))
  refine OperationFibre.exists_dropValue (p := RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) (@existsUnique_factor_of_leftFibrations _ _ _ _ _ hL)
    (isPullback_localChains k H X) (leftFibrations_localPoints hL) hq
    (isUniversallyLeftAdjointable_toOutputIdentity hL hH)
    (isEquivalence_hoPullback_localTransport hL hH) hP V (isTupleClass_halfTwisted hH) hV
    (r := r) hr (hf ▸ keepsColours_positionMap _ _) (fun _ => rfl) hφ (S := insertedStep J)
      ⟨fun z => J.union.app ((twice (localForget hL _)).obj z), fun _ => J.isMapOver_union _,
        fun _ _ φ => J.union.naturality ((twice (localForget hL _)).map φ)⟩
      ⟨fun z => J.kept.app ((twice (localForget hL _)).obj z), fun _ => J.isMapOver_kept _,
        fun _ _ φ => J.kept.naturality ((twice (localForget hL _)).map φ)⟩ (fun A hA => ?_)
      fun hb A B hA hB hα => ?_
  · refine (congrArg (fun f => IsUnitVertex (Prestack.qcohProj
      (localFibre hL (forgetOperation c)).deRham) (f.app _ A).1) (congrArg₂ (fun f g => f ≫ g ≫
        dmodPullback (insertedStep J)) ?_ ?_)).mp (hu A hA)
    · rfl
    · rfl
  have h := attachStep_eq_some_iff hc j p r
  have hM₀ := mem_zeroCrystals_of_isPointwiseTensorOf hL hH h hb (S := idleLocus hL hc j p) 0
    (fun _ => mem_idleLocus) (hz _ hα)
  have hM := negatedAtInputs_of_isPointwiseTensorOf hL hH h hb (injective_newStep_keptStep r) hA
  exact bijective_map_insertedStep hH J hM₀ (hM ⟨newStep (single c), rfl, rfl⟩)
    (negatedCrystals_output hL hH hB rfl rfl)

end SatakeTheory

end
