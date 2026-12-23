import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.PositionSheaves
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TensorPush
import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.FamilyCarries

/-!
# Transports of sheaves as push-forwards of tensor products

Let sheaves on spaces over operations form a coCartesian fibration over the operators, on a full
part that has the ends of its universal edges.  Transport along an operator then pushes forward, at
each output, the tensor product of the pullbacks of the sheaves at its inputs.

## Main definitions and results

* `SatakeTheory.IsOperationMap`: maps of prestacks of points over a map of operations.
* `SatakeTheory.OutputMaps`: the maps from the points over an output to those at the positions.
* `SatakeTheory.exists_carries_push`: transports push forward tensor products.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionPoints positionOperation)

noncomputable section

namespace SatakeTheory

/-- The families under the objects of the fibre of a full part. -/
theorem toFullFibre_ι {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {B E W : SSet.{u}}
    {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u}}
    (P : Set ((correspondenceFamily ω β p) _⦋0⦌)) (σ₀ : ComposableArrows O 0) :
    toFullFibre P σ₀ ≫ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
        correspondenceFamily.proj ω β p) σ₀).ι ≫ (InfinityCat.fullSubcomplex _ P).ι =
      (sectionsInto P σ₀).ι ≫ toFamily ω β p σ₀ := by
  rw [toFullFibre, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W K : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a))

/-- A map of the prestacks of points over two operations with paths to it over a map of operations
that are constant in the algebras. -/
def IsOperationMap {ρ ρ' : Operation π} (g : ρ ⟶ ρ')
    (h : operationPrestack ω a hW ρ ⟶ operationPrestack ω a hW ρ') : Prop :=
  ∃ L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W,
    L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk g).edge ∧
      L ≫ a = fst _ _ ≫ operationPoints.base ω a ρ ∧ ι₀ ≫ L = pullback.snd _ _ ∧
        ι₁ ≫ L = Prestack.Hom.points h ≫ pullback.snd _ _

/-- A map of prestacks over a map of parts is a transported map of dg points. -/
theorem isTransportedMap_dgPoints {σ : ComposableArrows O 1} {x y : SubOperation π σ} (f : x ⟶ y)
    {h : operationPrestack ω a hW ((SubOperation.toOperation σ).obj x) ⟶
      operationPrestack ω a hW ((SubOperation.toOperation σ).obj y)}
    (hh : IsOperationMap hW ((SubOperation.toOperation σ).map f) h) :
    IsTransportedMap (ω := pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f
      (Prestack.dgPoints.algebra (operationPrestack ω a hW ((SubOperation.toOperation σ).obj y)))
      ((operationDGPointsIso hW _).inv ≫ Prestack.dgPointsMap h)
      (operationDGPointsIso hW _).inv := by
  obtain ⟨L, hω, ha, h₀, h₁⟩ := hh
  obtain ⟨T, hT⟩ := exists_partTransport_operationPrestack hW f h L
    (hω.trans (congrArg (snd _ _ ≫ ·) (Hecke.partEdge_toOperation f).symm)) ha h₀ h₁
  refine ⟨T, fst _ _ ≫ (operationDGPointsIso hW _).inv ≫ Prestack.dgPointsMap h, ?_,
    ι₀_fst_assoc _ _, (ι₁_fst_assoc _ _).trans ((Iso.inv_comp_eq _).2 ?_)⟩
  · rw [Category.assoc, Category.assoc, Prestack.dgPointsMap_algebra]
    exact congrArg (fst _ _ ≫ ·) ((Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hW _).symm)
  · rw [← Category.assoc, hT, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {Y Z : O} (f : Y ⟶ Z)

/-- The operation of an operator at an output. -/
abbrev operationAtOutput (c : Fin (π.obj Z).card) : Operation π :=
  (SubOperation.toOperation (ComposableArrows.mk₁ f)).obj (startPart c)

variable {f} in
/-- The map from the operation at an output to an input sent to it. -/
abbrev toInputPosition {c : Fin (π.obj Z).card} {i : Fin (π.obj Y).card}
    (h : positionMap π f i = some c) :
    operationAtOutput f c ⟶ positionOperation (ComposableArrows.mk₀ Y) i :=
  (SubOperation.toOperation (ComposableArrows.mk₁ f)).map (toInput h)

/-- The map from the operation at an output to the output. -/
abbrev toOutputPosition (c : Fin (π.obj Z).card) :
    operationAtOutput f c ⟶ positionOperation (ComposableArrows.mk₀ Z) c :=
  (SubOperation.toOperation (ComposableArrows.mk₁ f)).map (pushHom c)

/-- The prestack of the points over the operation at an output. -/
abbrev outputPrestack (c : Fin (π.obj Z).card) : Prestack k :=
  operationPrestack ω a hW (operationAtOutput f c)

/-- The maps from the points over the operation at an output to those at the inputs sent to it and
to those at the output. -/
structure OutputMaps (c : Fin (π.obj Z).card) where
  /-- The number of inputs. -/
  card : ℕ
  /-- The inputs in order. -/
  input : Fin card → Fin (π.obj Y).card
  strictMono : StrictMono input
  mem_range : ∀ i, positionMap π f i = some c ↔ i ∈ Set.range input
  /-- The map to the points at an input. -/
  toInput : ∀ i, outputPrestack hW f c ⟶ positionPrestack hW (ComposableArrows.mk₀ Y) (input i)
  isOperationMap_toInput : ∀ i,
    IsOperationMap hW (toInputPosition ((mem_range (input i)).2 ⟨i, rfl⟩)) (toInput i)
  /-- The map to the points at the output. -/
  toOutput : outputPrestack hW f c ⟶ positionPrestack hW (ComposableArrows.mk₀ Z) c
  isOperationMap_toOutput : IsOperationMap hW (toOutputPosition f c) toOutput

/-- These maps exist, with any given map to the points at the output. -/
theorem exists_outputMaps {c : Fin (π.obj Z).card}
    {h : outputPrestack hW f c ⟶ positionPrestack hW (ComposableArrows.mk₀ Z) c}
    (hh : IsOperationMap hW (toOutputPosition f c) h) :
    ∃ M : OutputMaps hW f c, M.toOutput = h := by
  classical
  let s : Finset (Fin (π.obj Y).card) := Finset.univ.filter fun i => positionMap π f i = some c
  have hs : ∀ i, positionMap π f i = some c ↔ i ∈ Set.range (s.orderEmbOfFin rfl) := fun i => by
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  choose φ hφ using fun i : Fin s.card => exists_operationPrestackMap hW
    (toInputPosition (f := f) ((hs (s.orderEmbOfFin rfl i)).2 ⟨i, rfl⟩))
  exact ⟨⟨s.card, s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).strictMono, hs, φ, hφ, h, hh⟩, rfl⟩

variable {f} [CharZero k] (M : ∀ c, OutputMaps hW f c)

/-- **Families of universal edges of sheaves** from universal transformations at the outputs. -/
theorem exists_family_of_sheaves {a' : K ⟶ sheavesOver ω a (ComposableArrows.mk₀ Y)}
    {b' : K ⟶ sheavesOver ω a (ComposableArrows.mk₀ Z)}
    (ht : ∀ c, ∃ x pr t, IsUniversalTransformation (p := moduleFamilyProj k)
      (k := Prestack.dgPoints.algebra (outputPrestack hW f c))
      (y := Prestack.dgPoints.algebra (positionPrestack hW (ComposableArrows.mk₀ Z) c))
      (fun i => (a' ≫ positionSheaf hW (ComposableArrows.mk₀ Y) ((M c).input i) ≫
        Prestack.underlyingPullback ((M c).toInput i)) ≫
          (Prestack.QCoh (outputPrestack hW f c)).ι)
      ((b' ≫ positionSheaf hW (ComposableArrows.mk₀ Z) c) ≫
        (Prestack.QCoh (positionPrestack hW (ComposableArrows.mk₀ Z) c)).ι)
      (Prestack.dgPointsMap (M c).toOutput) (Prestack.dgPointsMap_algebra (M c).toOutput) x pr t) :
    ∃ F : K ⊗ Δ[1] ⟶ operationSheaves ω a,
      F ≫ correspondenceFamily.proj _ _ _ =
        snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
      ι₀ ≫ F = a' ≫ toFamily _ _ _ _ ∧ ι₁ ≫ F = b' ≫ toFamily _ _ _ _ ∧
      ∀ l : K _⦋0⦌, IsUniversalEdge (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
        (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hp : InnerFibration (moduleFamilyProj k) := hq.1.1
  obtain ⟨a₁, ha₁, hva⟩ := exists_cast_vertexSections (σ₀ := ComposableArrows.mk₀ Y)
    (σ₁ := startTuple (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl) a'
  obtain ⟨b₁, hb₁, hvb⟩ := exists_cast_vertexSections (σ₀ := ComposableArrows.mk₀ Z)
    (σ₁ := endTuple (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl) b'
  have hj : ∀ c : Fin (π.obj Z).card,
      IsJoinedAt (σ := ComposableArrows.mk₁ f) (p := moduleFamilyProj k) a₁ b₁ c := fun c => by
    obtain ⟨x, pr, t, ht⟩ := ht c
    let va := fun i => positionValue hW a' ((M c).input i)
    let vb := positionValue hW b' c
    have : IsIso vb.map := isIso_positionValue_map hW b' c
    refine isJoinedAt_of_spaces hq (card_leaves_startPart (M c).strictMono (M c).mem_range)
      (M c).strictMono (fun i => toInput (((M c).mem_range ((M c).input i)).2 ⟨i, rfl⟩))
      (fun i => ⟨(va i).space, (va i).base, (va i).map, (va i).map_base, (va i).sections,
        hva HEq.rfl HEq.rfl (va i).map_base _ _ (va i).valueAt_eq⟩)
      ⟨vb.space, vb.base, vb.map, vb.map_base, vb.sections,
        hvb HEq.rfl HEq.rfl vb.map_base _ _ vb.valueAt_eq⟩
      (MarkedPair.descends_of_isIso hp vb.map)
      (J := (operationDGPointsIso hW (operationAtOutput f c)).inv)
      ((Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hW _).symm)
      (MarkedPair.descends_of_isIso hp _) (g := fun i => Prestack.dgPointsMap ((M c).toInput i))
      (fun i => Prestack.dgPointsMap_algebra ((M c).toInput i))
      (fun i => isTransportedMap_dgPoints hW _ ((M c).isOperationMap_toInput i))
      (g' := Prestack.dgPointsMap (M c).toOutput) (Prestack.dgPointsMap_algebra (M c).toOutput)
      (isTransportedMap_dgPoints hW _ (M c).isOperationMap_toOutput) (x := x) (pr := pr) (u := t) ?_
    refine Eq.mp (congrArg (fun s => IsUniversalTransformation (p := moduleFamilyProj k)
      (k := Prestack.dgPoints.algebra (outputPrestack hW f c))
      (y := Prestack.dgPoints.algebra (positionPrestack hW (ComposableArrows.mk₀ Z) c)) s
      ((b' ≫ positionSheaf hW (ComposableArrows.mk₀ Z) c) ≫
        (Prestack.QCoh (positionPrestack hW (ComposableArrows.mk₀ Z) c)).ι)
      (Prestack.dgPointsMap (M c).toOutput) (Prestack.dgPointsMap_algebra (M c).toOutput) x pr t)
      (funext fun i => ?_)) ht
    exact (congrArg (· ≫ (Prestack.QCoh (outputPrestack hW f c)).ι)
      (Category.assoc _ _ _).symm).trans (underlyingPullback_ι ((M c).toInput i)
        (a' ≫ positionSheaf hW (ComposableArrows.mk₀ Y) ((M c).input i)))
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ :=
    exists_family_of_isJoinedAt (a := a₁) (b := b₁) (leftFibrations_dgLift hW) hq hj
  exact ⟨F, hF, hF₀.trans ha₁, hF₁.trans hb₁, hFu⟩

variable {P : Set ((operationSheaves ω a) _⦋0⦌)} (hA : IsCoCartesianFibration (fullPartProj P))
  (hend : ∀ e, IsUniversalEdge (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) e →
      (operationSheaves ω a).δ 1 e ∈ P → (operationSheaves ω a).δ 0 e ∈ P)

include hA hend in
/-- **Transport pushes forward tensor products** in a full part of the sheaves that has the ends of
its universal edges. -/
theorem exists_carries_push
    {l : ∀ c, (Prestack.QCoh (outputPrestack hW f c) : SSet.{u + 1}) ⟶
      (Prestack.QCoh (positionPrestack hW (ComposableArrows.mk₀ Z) c) : SSet.{u + 1})}
    (hl : ∀ c, IsSheafPush (M c).toOutput (l c))
    {b : ∀ c, (sectionsInto P (ComposableArrows.mk₀ Y) : SSet.{u + 1}) ⟶
      (Prestack.QCoh (outputPrestack hW f c) : SSet.{u + 1})}
    (ht : ∀ c, ∃ x pr t, IsPointwiseTensorOf (Prestack.qcohProj (outputPrestack hW f c))
      (fun i => (sectionsInto P (ComposableArrows.mk₀ Y)).ι ≫
        positionSheaf hW (ComposableArrows.mk₀ Y) ((M c).input i) ≫
          Prestack.underlyingPullback ((M c).toInput i)) x pr (b c) t) :
    ∃ G : (sectionsInto P (ComposableArrows.mk₀ Y) : SSet.{u + 1}) ⟶
        (sectionsInto P (ComposableArrows.mk₀ Z) : SSet.{u + 1}),
      (∀ c, (G ≫ (sectionsInto P _).ι) ≫ positionSheaf hW (ComposableArrows.mk₀ Z) c = b c ≫ l c) ∧
      Carries (fullPartProj P) f (toFullFibre P (ComposableArrows.mk₀ Y))
        (G ≫ toFullFibre P (ComposableArrows.mk₀ Z)) := by
  obtain ⟨b', hb'⟩ := exists_hom_positionSheaf hW (σ₀ := ComposableArrows.mk₀ Z) fun c => b c ≫ l c
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ := exists_family_of_sheaves hW M
    (a' := (sectionsInto P (ComposableArrows.mk₀ Y)).ι) (b' := b') fun c => by
      obtain ⟨x, pr, t, ht⟩ := ht c
      obtain ⟨u, hu⟩ := (hl c).exists_universal ht
      exact ⟨x, pr, u, hb' c ▸ hu⟩
  have hP : ∀ v : (sectionsInto P (ComposableArrows.mk₀ Y) : SSet.{u + 1}) _⦋0⦌,
      (toFamily _ _ _ _).app _ (b'.app _ v) ∈ P := fun v =>
    Set.mem_of_eq_of_mem (MapEdge.component F hF₀ hF₁ v).tgt_eq.symm (hend _ (hFu v)
      (Set.mem_of_eq_of_mem (MapEdge.component F hF₀ hF₁ v).src_eq
        ((vertex_mem_fullSubcomplex_iff v.1).1 v.2)))
  refine ⟨Subcomplex.lift b' (range_le_fullSubcomplex _ hP), fun c => by
    rw [Subcomplex.lift_ι, hb'], ?_⟩
  refine carries_of_isUniversalEdge (leftFibrations_dgLift hW) rfl hA hF
    (hF₀.trans (toFullFibre_ι P (ComposableArrows.mk₀ Y)).symm) (hF₁.trans ?_) hFu
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (toFullFibre_ι P (ComposableArrows.mk₀ Z)).symm)
  rw [Subcomplex.lift_ι_assoc]

end SatakeTheory

end
