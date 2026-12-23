import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ConstantOutputs
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.FamilyProducts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.TupleTransport
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.CouniversalSquares
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.StepTransport

/-!
# Couniversal arrows of sheaves with a datum

Let a space of points over operations be the product of another one with a prestack along whose
products pullback of sheaves is fully faithful.  Transport of sheaves over a tuple along an operator
carries couniversal arrows out of pulled back sheaves to colocal ones if at most one of the sheaves
at the inputs of each output is not pulled back.

## Main definitions and results

* `MainEquivalence.tuplePullback`: pullback of sheaves over a tuple.
* `MainEquivalence.IsPulledBackAt`: the sheaf at a position is pulled back.
* `MainEquivalence.isColocal_leftAdjoint_map`: left adjoints of pullback keep colocal arrows.
* `MainEquivalence.IsAlgebraDatum.exists_transport`: transport of sheaves with a datum.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence LanglandsStatement
open DerivedGeometry.Prestack (Hom.points dgPoints.algebra sheafPullback
  IsUniversallyLeftAdjointable)
open InfinityCat.Operators
open LanglandsTheory.Sections (positionOperation pullbackSections)

noncomputable section

namespace SatakeTheory

/-- Universal arrows between values of a full functor are invertible. -/
theorem isIso_of_universal {C D : Type*} [Category* C] [Category* D] {Φ : C ⥤ D} (hΦ : Φ.Full)
    {b : C} {w : D} {e : Φ.obj b ⟶ w}
    (he : ∀ b', Function.Bijective fun ψ : b' ⟶ b => Φ.map ψ ≫ e) (hw : Φ.essImage w) :
    IsIso e := by
  obtain ⟨b', ⟨i⟩⟩ := hw
  obtain ⟨ψ, hψ⟩ := (he b').2 i.hom
  have hψ : Φ.map ψ ≫ e = i.hom := hψ
  have hψ' : Φ.preimage (e ≫ i.inv) ≫ ψ = 𝟙 b := (he b).1 (by simp [hψ])
  exact ⟨i.inv ≫ Φ.map ψ, by simpa using congrArg Φ.map hψ', by simp [hψ]⟩

/-- Families of colocal arrows are colocal. -/
theorem isColocal_pi {I : Type*} {C D : I → Type*} [∀ i, Category* (C i)] [∀ i, Category* (D i)]
    {F : ∀ i, C i ⥤ D i} {w w' : ∀ i, D i} {e : w ⟶ w'} (h : ∀ i, IsColocal (F i) (e i)) :
    IsColocal (Functor.pi F) e := fun b =>
  Function.Bijective.piMap fun i => h i (b i)

end SatakeTheory

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback of sheaves is fully faithful when it is so on the monoidal homotopy categories. -/
theorem full_and_faithful_sheafPullback {X Y : Prestack k} {φ : X ⟶ Y}
    (h : (colourPullback φ).Full ∧ (colourPullback φ).Faithful) :
    (sheafPullback φ).Full ∧ (sheafPullback φ).Faithful := by
  obtain ⟨h₁, h₂⟩ := h
  have hX : (toSheafColours X).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor X)
  have hY : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  let i : toSheafColours Y ⋙ colourPullback φ ≅ sheafPullback φ ⋙ toSheafColours X :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  have : (sheafPullback φ ⋙ toSheafColours X).Full := .of_iso i
  have : (sheafPullback φ ⋙ toSheafColours X).Faithful := .of_iso i
  exact ⟨.of_comp_faithful _ (toSheafColours X), .of_comp _ (toSheafColours X)⟩

section Positions

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)}
  {a' : M ⟶ animatedAlgebras k} {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a')
  (hW : SSet.leftFibrations (lift ω a)) (hM : SSet.leftFibrations (lift ω' a')) (Y : O)

/-- Pullback of sheaves over a tuple, on homotopy categories. -/
def tuplePullback : hoFunctor.obj (sheavesOver ω a (.mk₀ Y) : SSet.{u + 1}) ⥤
    hoFunctor.obj (sheavesOver ω' a' (.mk₀ Y) : SSet.{u + 1}) :=
  (hoFunctor.map (pullbackSections (moduleFamilyProj k) (.mk₀ Y) (dgPointsOverMap g ha)
    (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))).toFunctor

variable {Y} in
/-- The sheaf at a position, on homotopy categories. -/
def valueAtPosition (i : Fin (π.obj Y).card) :
    hoFunctor.obj (sheavesOver ω a (.mk₀ Y) : SSet.{u + 1}) ⥤
      Prestack.qcohHo.obj (op (positionPrestack hW (.mk₀ Y) i)) :=
  (hoFunctor.map (positionSheaf hW (.mk₀ Y) i)).toFunctor

variable {Y} in
/-- Pullback of sheaves at a position. -/
def positionPullback (i : Fin (π.obj Y).card) :
    Prestack.qcohHo.obj (op (positionPrestack hW (.mk₀ Y) i)) ⥤
      Prestack.qcohHo.obj (op (positionPrestack hM (.mk₀ Y) i)) :=
  sheafPullback (operationPrestackMap hω ha hW hM (positionOperation (.mk₀ Y) i))

variable {Y} in
/-- The sheaf at a position of a tuple is pulled back. -/
def IsPulledBackAt (v : hoFunctor.obj (sheavesOver ω' a' (.mk₀ Y) : SSet.{u + 1}))
    (i : Fin (π.obj Y).card) : Prop :=
  (positionPullback hω ha hW hM i).essImage ((valueAtPosition hM i).obj v)

/-- Pullback of sheaves over a tuple is pullback at each position. -/
theorem nonempty_tuplePullback_comp (i : Fin (π.obj Y).card) :
    Nonempty (tuplePullback hω ha Y ⋙ valueAtPosition hM i ≅
      valueAtPosition hW i ⋙ positionPullback hω ha hW hM i) :=
  ⟨eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
    ((congrArg (fun F => (hoFunctor.map F).toFunctor)
      (pullbackSections_positionSheaf hω ha hW hM (.mk₀ Y) i)).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))))⟩

end Positions

variable [Quasicategory (DGAlgebra k)] {A C : Prestack k} {d : C ⟶ A} (hd : IsPerfectCover d)
  (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))

include hd hA in
/-- **Left adjoints of pullback keep colocal arrows** for pullback along products with `A`. -/
theorem isColocal_leftAdjoint_map {D W D' W' : Prestack k} {q : W ⟶ D}
    (hq : IsUniversallyLeftAdjointable q) {b : D' ⟶ D} {e : W' ⟶ W} {r : W' ⟶ D'} {a : D' ⟶ A}
    (h : IsPullback (Hom.points a) (Hom.points b) A.proj D.proj)
    (h' : IsPullback (Hom.points r) (Hom.points e) (Hom.points b) (Hom.points q))
    {L : Prestack.qcohHo.obj (op W') ⥤ Prestack.qcohHo.obj (op D')} (hL : L ⊣ sheafPullback r)
    {w w' : Prestack.qcohHo.obj (op W')} {m : w ⟶ w'} (hm : IsColocal (sheafPullback e) m) :
    IsColocal (sheafPullback b) (L.map m) := by
  have hl := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hq
  have hw : (toSheafColours W').IsEquivalence := isEquivalence_underlyingToColours (sheafTensor W')
  have hd : (toSheafColours D').IsEquivalence := isEquivalence_underlyingToColours (sheafTensor D')
  obtain ⟨-, S, ⟨hS⟩⟩ := exists_rightAdjoint_of_isPullback hA (isPullback_points_comp h h')
  obtain ⟨-, T, ⟨hT⟩⟩ := exists_rightAdjoint_of_isPullback hA h
  let E := (toSheafColours W').asEquivalence
  let E' := (toSheafColours D').asEquivalence
  let j : E'.inverse ⋙ sheafPullback r ⋙ E.functor ≅ colourPullback r :=
    Functor.isoWhiskerLeft _
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback r)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E'.counitIso _ ≪≫
        Functor.leftUnitor _
  let hL' : E.inverse ⋙ L ⋙ E'.functor ⊣ colourPullback r :=
    (E.symm.toAdjunction.comp (hL.comp E'.toAdjunction)).ofNatIsoRight
      ((Functor.associator _ _ _) ≪≫ j)
  obtain ⟨i⟩ := nonempty_rightAdjoint_comp_iso_of_isPullback ‹_› hA hq h h' hS hT
    (CategoryTheory.Adjunction.ofIsRightAdjoint (colourPullback q)) hL'
  rw [← isColocal_toSheafColours_iff] at hm ⊢
  rw [isColocal_iff_isIso hS] at hm
  rw [isColocal_iff_isIso hT]
  let j' : E.functor ⋙ S ⋙ (colourPullback q).leftAdjoint ≅ L ⋙ E'.functor ⋙ T :=
    Functor.isoWhiskerLeft E.functor i ≪≫
      Functor.isoWhiskerRight E.unitIso.symm (L ⋙ E'.functor ⋙ T)
  have hm : IsIso (S.map (E.functor.map m)) := hm
  exact (NatIso.isIso_map_iff j' m).1
    ((colourPullback q).leftAdjoint.map_isIso (S.map (E.functor.map m)))

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)}
  {a' : M ⟶ animatedAlgebras k} {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a')
  (hW : SSet.leftFibrations (lift ω a)) (hM : SSet.leftFibrations (lift ω' a')) {b : M ⟶ A.points}
  (sq : IsPullback b g A.proj a)
  (hfull : ∀ {D D' : Prestack k} {r : D' ⟶ A} {e : D' ⟶ D},
    IsPullback (Hom.points r) (Hom.points e) A.proj D.proj →
      (colourPullback e).Full ∧ (colourPullback e).Faithful)
  {Y Z : O} {f : Y ⟶ Z}

include sq hA hfull in
/-- **Tensor products of pullbacks of couniversal arrows** over a tuple are colocal if at most one
of the sheaves at the inputs is not pulled back. -/
theorem isColocal_tensor_inputs {c : Fin (π.obj Z).card} (N : OutputMaps hM f c)
    {p : ∀ i, outputPrestack hW f c ⟶ positionPrestack hW (ComposableArrows.mk₀ Y) (N.input i)}
    (hp : ∀ i, IsPullback (Hom.points (operationPrestackMap hω ha hW hM (operationAtOutput f c)))
      (Hom.points (N.toInput i)) (Hom.points (p i)) (Hom.points (operationPrestackMap hω ha hW hM
        (positionOperation (ComposableArrows.mk₀ Y) (N.input i))))) {x pr t'}
    {t : sheavesOver ω' a' (.mk₀ Y) ⟶ (Prestack.QCoh (outputPrestack hM f c) : SSet.{u + 1})}
    (ht : IsPointwiseTensorOf (Prestack.qcohProj (outputPrestack hM f c))
      (fun i => positionSheaf hM (.mk₀ Y) (N.input i) ≫ Prestack.underlyingPullback (N.toInput i))
        x pr t t')
    {u : hoFunctor.obj (sheavesOver ω a (.mk₀ Y) : SSet.{u + 1})}
    {v : hoFunctor.obj (sheavesOver ω' a' (.mk₀ Y) : SSet.{u + 1})}
    (m : (tuplePullback hω ha Y).obj u ⟶ v)
    (hm : ∀ u', Function.Bijective fun ψ : u' ⟶ u => (tuplePullback hω ha Y).map ψ ≫ m)
    (hv : ∀ i j, ¬ IsPulledBackAt hω ha hW hM v (N.input i) →
      ¬ IsPulledBackAt hω ha hW hM v (N.input j) → i = j) :
    IsColocal (sheafPullback (operationPrestackMap hω ha hW hM (operationAtOutput f c)))
      ((hoFunctor.map t).toFunctor.map m) := by
  have h₁ : (Functor.pi' fun i => valueAtPosition hW (Y := Y) i).IsEquivalence :=
    isEquivalence_pi'_sheavesOver hW Y
  have h₂ : (Functor.pi' fun i => valueAtPosition hM (Y := Y) i).IsEquivalence :=
    isEquivalence_pi'_sheavesOver hM Y
  let α := fun i => (nonempty_tuplePullback_comp hω ha hW hM Y i).some
  have hθ := bijective_component α hm
  have hr := fun ρ =>
    SatakeTheory.MainEquivalence.exists_isPullback_operationPrestackMap hω ha hW hM sq ρ
  obtain ⟨G, adj, hadj⟩ := exists_projection_of_hasCompactUnits
    (hasCompactUnits_operationPrestackMap hω ha hW hM sq hA (operationAtOutput f c)).1
    (hasCompactUnits_operationPrestackMap hω ha hW hM sq hA (operationAtOutput f c)).2
  have hΦ := fun ρ => full_and_faithful_sheafPullback (hfull (hr ρ).choose_spec.2)
  have key : ∀ i, (hoFunctor.map (positionSheaf hM (.mk₀ Y) (N.input i) ≫
      Prestack.underlyingPullback (N.toInput i))).toFunctor =
        valueAtPosition hM (N.input i) ⋙ sheafPullback (N.toInput i) := fun i =>
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have hP : ∀ i, IsPulledBackAt hω ha hW hM v (N.input i) →
      IsPulledIso (operationPrestackMap hω ha hW hM (operationAtOutput f c))
        ((hoFunctor.map (positionSheaf hM (.mk₀ Y) (N.input i) ≫
          Prestack.underlyingPullback (N.toInput i))).toFunctor.map m) := fun i hi => by
    have h := isIso_of_universal (hΦ _).1 (hθ (N.input i)) hi
    have h := (isIso_comp_left_iff ((α (N.input i)).inv.app u) _).1 h
    rw [key i]
    refine ⟨(sheafPullback (N.toInput i)).map_isIso ((valueAtPosition hM (N.input i)).map m), ?_⟩
    have w : N.toInput i ≫ operationPrestackMap hω ha hW hM (positionOperation (.mk₀ Y)
        (N.input i)) = operationPrestackMap hω ha hW hM (operationAtOutput f c) ≫ p i :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hp i).w.symm)
    exact ⟨_, ⟨eqToIso (Functor.congr_obj (Prestack.sheafPullback_square w).symm _) ≪≫
      (sheafPullback (N.toInput i)).mapIso ((α (N.input i)).app u).symm⟩⟩
  have := MarkedPair.quasicategory_sectionsOver (innerFibration_moduleFamilyProj k)
    (LanglandsSpectral.vertexBase (Limits.pullback.fst a' (toAnimated k) ≫ ω')
      (Limits.pullback.snd a' (toAnimated k)) (.mk₀ Y))
  refine isColocal_tensor ht adj hadj m (fun i => ?_) fun i j hi hj =>
    hv i j (fun h => hi (hP i h)) fun h => hj (hP j h)
  have h := isColocal_map_of_couniversal
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) (hr _).choose_spec.2
      A.property) (exists_rightAdjoint_of_isPullback hA (hr _).choose_spec.2).1 (hp i)
        (Prestack.isPointwiseEquivalence_id _) (Category.id_comp _) (Category.id_comp _)
          (hΦ _).1 (hΦ _).2 _ (hθ (N.input i))
  exact (congrArg (fun F => IsColocal _ (F.map m)) (key i)).mpr (isColocal_of_component _ h)

variable (hg : IsAlgebraDatum g a) (hU : ∀ c, HasAdjointablePush hW (toOutputPosition f c))

include sq hd hA hfull hg hU in
/-- **Transport carries couniversal arrows to colocal ones** if at most one of the sheaves at the
inputs of each output is not pulled back. -/
theorem IsAlgebraDatum.exists_transport :
    ∃ (T : sheavesOver ω' a' (.mk₀ Y) ⟶ sheavesOver ω' a' (.mk₀ Z))
      (E : sheavesOver ω' a' (.mk₀ Y) ⊗ Δ[1] ⟶ operationSheaves ω' a'),
      E ≫ correspondenceFamily.proj _ _ _ =
          snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ι₀ ≫ E = toFamily _ _ _ _ ∧ ι₁ ≫ E = T ≫ toFamily _ _ _ _ ∧
        (∀ l : (sheavesOver ω' a' (.mk₀ Y)) _⦋0⦌, IsUniversalEdge
          (Limits.pullback.fst a' (toAnimated k) ≫ ω') (Limits.pullback.snd a' (toAnimated k))
          (moduleFamilyProj k) (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ E))) ∧
        ∀ {u v} (m : (tuplePullback hω ha Y).obj u ⟶ v),
          (∀ u', Function.Bijective fun ψ : u' ⟶ u => (tuplePullback hω ha Y).map ψ ≫ m) →
            (∀ ⦃i j c⦄, positionMap π f i = some c → positionMap π f j = some c →
              ¬ IsPulledBackAt hω ha hW hM v i → ¬ IsPulledBackAt hω ha hW hM v j → i = j) →
                IsColocal (tuplePullback hω ha Z) ((hoFunctor.map T).toFunctor.map m) := by
  choose N hq p hp using fun c => hg.exists_outputMaps hω ha hM (hU c)
  choose q hq hq' using hq
  obtain ⟨T, E, hE, hE₀, hE₁, hEu, hT⟩ := exists_sheavesOver_transport hM N fun c =>
    isUniversallyLeftAdjointable_of_isPullback
      (leftFibrations_operationPrestackMap hω ha hW hM hg.leftFibrations _) (hq' c) (hq c)
  refine ⟨T, E, hE, hE₀, hE₁, hEu, fun {u v} m hm hv => ?_⟩
  have h₁ : (Functor.pi' fun i => valueAtPosition hW (Y := Z) i).IsEquivalence :=
    isEquivalence_pi'_sheavesOver hW Z
  have h₂ : (Functor.pi' fun i => valueAtPosition hM (Y := Z) i).IsEquivalence :=
    isEquivalence_pi'_sheavesOver hM Z
  let α : tuplePullback hω ha Z ⋙ (Functor.pi' fun i => valueAtPosition hM (Y := Z) i) ≅
      (Functor.pi' fun i => valueAtPosition hW (Y := Z) i) ⋙
        Functor.pi fun i => positionPullback hω ha hW hM i :=
    NatIso.pi' fun i => (nonempty_tuplePullback_comp hω ha hW hM Z i).some
  refine (isColocal_map_iff α).1 (isColocal_pi fun c => ?_)
  obtain ⟨x, pr, t, t', l, ht, ⟨hl⟩, hTc⟩ := hT c
  obtain ⟨r, -, hr⟩ := SatakeTheory.MainEquivalence.exists_isPullback_operationPrestackMap hω ha hW hM
    sq (positionOperation (.mk₀ Z) c)
  have h := isColocal_leftAdjoint_map hd hA (hq c) hr (hq' c).flip hl
    (isColocal_tensor_inputs hA hω ha hW hM sq hfull (N c) (hp c) ht m hm fun i j hi hj =>
      (N c).strictMono.injective (hv (((N c).mem_range _).2 ⟨i, rfl⟩)
        (((N c).mem_range _).2 ⟨j, rfl⟩) hi hj))
  have e : (hoFunctor.map T).toFunctor ⋙ valueAtPosition hM c =
      (hoFunctor.map t).toFunctor ⋙ (hoFunctor.map l).toFunctor :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      ((congrArg (fun F => (hoFunctor.map F).toFunctor) hTc).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  exact (congrArg (fun F => IsColocal _ (F.map m)) e).mpr h

end MainEquivalence

end
