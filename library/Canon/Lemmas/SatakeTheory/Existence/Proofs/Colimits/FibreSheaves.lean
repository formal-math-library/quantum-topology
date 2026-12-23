import Canon.Lemmas.InfinityCat.PrLLimits.ProductColimit
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportPush
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus

/-!
# The sheaves at the positions of an object of a fibre

The objects over a tuple in a full family of sheaves on spaces over operations are, up to
equivalence, families of sheaves at its positions.  Transport along an operator is, at each output,
the push-forward of the tensor product of the pullbacks of the sheaves at its inputs.

## Main definitions and results

* `SatakeTheory.IsPositionSheaf`: functors from a fibre that give the sheaves at a position.
* `SatakeTheory.isColimitCocone_of_isPositionSheaf`: colimits in a fibre are found at the positions.
* `SatakeTheory.exists_transport_comp`, `SatakeTheory.exists_transport_formula`: transport along an
  operator.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W L : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a))
  {P : Set ((operationSheaves ω a) _⦋0⦌)} (hP : IsClosedUnderEquivalences P)

include hW hP in
/-- The fibre of a full part over a tuple consists of sheaves over it, up to equivalence. -/
theorem exists_inverse_toFullFibre (σ₀ : ComposableArrows O 0) :
    ∃ δ : (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) ⟶ (sectionsInto P σ₀ : SSet.{u + 1}),
      AreNaturallyEquivalent (𝟙 _) (toFullFibre P σ₀ ≫ δ) ∧
        AreNaturallyEquivalent (δ ≫ toFullFibre P σ₀) (𝟙 _) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := innerFibration_proj_of_leftFibration _ _ (leftFibrations_dgLift hW)
    (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  exact (isEquivalence_toFullFibre hP σ₀ (isCoCartesianFibration_moduleFamilyProj k)).2.2

variable {σ₀ : ComposableArrows O 0} {r : Fin (π.obj (σ₀.obj 0)).card}

/-- A functor gives the sheaves at a position of the objects of a fibre of a full part. -/
def IsPositionSheaf (S : (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) ⟶
    (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1})) : Prop :=
  AreNaturallyEquivalent (toFullFibre P σ₀ ≫ S) ((sectionsInto P σ₀).ι ≫ positionSheaf hW σ₀ r)

/-- These functors are the sheaf at the position of an inverse. -/
theorem IsPositionSheaf.areNaturallyEquivalent_inverse
    {S : (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) ⟶
      (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1})} (hS : IsPositionSheaf hW S)
    {δ : (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) ⟶ (sectionsInto P σ₀ : SSet.{u + 1})}
    (hδ : AreNaturallyEquivalent (δ ≫ toFullFibre P σ₀) (𝟙 _)) :
    AreNaturallyEquivalent (δ ≫ (sectionsInto P σ₀).ι ≫ positionSheaf hW σ₀ r) S := by
  have := Prestack.quasicategory_qcoh (positionPrestack hW σ₀ r)
  have h := (hS.comp_left δ).symm.trans ((congrArg (AreNaturallyEquivalent · _)
    (Category.assoc _ _ _)).mp (hδ.comp_right S))
  rwa [Category.id_comp] at h

include hP in
/-- Sheaves at a position exist. -/
theorem exists_isPositionSheaf (σ₀ : ComposableArrows O 0) (r : Fin (π.obj (σ₀.obj 0)).card) :
    ∃ S : (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) ⟶
      (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1}), IsPositionSheaf hW S := by
  obtain ⟨δ, hδ, -⟩ := exists_inverse_toFullFibre hW hP σ₀
  refine ⟨δ ≫ (sectionsInto P σ₀).ι ≫ positionSheaf hW σ₀ r, ?_⟩
  have := Prestack.quasicategory_qcoh (positionPrestack hW σ₀ r)
  have h := (hδ.comp_right ((sectionsInto P σ₀).ι ≫ positionSheaf hW σ₀ r)).symm
  rwa [Category.id_comp, Category.assoc] at h

include hP in
/-- **Colimits in a fibre are found at the positions.** -/
theorem isColimitCocone_of_isPositionSheaf
    {S : ∀ r, (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) ⟶
      (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1})}
    (hS : ∀ r, IsPositionSheaf hW (S r))
    {D : L ⊗ Δ[1] ⟶ (fibre (fullPartProj P) σ₀ : SSet.{u + 1})}
    {d : (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) _⦋0⦌} (hD : ι₁ ≫ D = SSet.const d)
    (h : ∀ r, InfinityCat.IsColimitCocone (D ≫ S r) ((S r).app _ d)) :
    InfinityCat.IsColimitCocone D d := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := innerFibration_proj_of_leftFibration _ _ (leftFibrations_dgLift hW)
    (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  have hE := isEquivalence_toFullFibre hP σ₀ (isCoCartesianFibration_moduleFamilyProj k)
  obtain ⟨_, _, δ, -, hδ⟩ := id hE
  have := fun r => Prestack.quasicategory_qcoh (positionPrestack hW σ₀ r)
  have hDδ : ι₁ ≫ D ≫ δ = SSet.const (δ.app _ d) := ι₁_comp_comp_eq_const δ hD
  have key : InfinityCat.IsColimitCocone (D ≫ δ) (δ.app _ d) := by
    refine isColimitCocone_of_comp_fullSubcomplex_ι _ _ (IsColimitCocone.of_isLimit_fan
      (isLimitPositionSheaf hW σ₀) (ι₁_comp_comp_eq_const _ hDδ) fun r => ?_)
    exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
      ((hS r).areNaturallyEquivalent_inverse hW hδ) hD).2 (h r)
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hδ hD).1
    ((hE.isColimitCocone_comp_iff hDδ).2 key)

variable (hA : IsCoCartesianFibration (fullPartProj P))
  (hend : ∀ e, IsUniversalEdge (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) e →
      (operationSheaves ω a).δ 1 e ∈ P → (operationSheaves ω a).δ 0 e ∈ P)
  {Y Z : O} {f : Y ⟶ Z} (M : ∀ c, OutputMaps hW f c)
  (hM : ∀ c, Prestack.IsUniversallyLeftAdjointable (M c).toOutput)
  {T : (fibre (fullPartProj P) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
    fibre (fullPartProj P) (nerveEquiv.symm Z)}
  (hT : IsAssociatedFunctor (fullPartProj P) (nerve.edgeMk f) T)
  {S : ∀ i, (fibre (fullPartProj P) (ComposableArrows.mk₀ Y) : SSet.{u + 1}) ⟶
    (Prestack.QCoh (positionPrestack hW (ComposableArrows.mk₀ Y) i) : SSet.{u + 1})}
  (hS : ∀ i, IsPositionSheaf hW (S i))
  {S' : ∀ c, (fibre (fullPartProj P) (ComposableArrows.mk₀ Z) : SSet.{u + 1}) ⟶
    (Prestack.QCoh (positionPrestack hW (ComposableArrows.mk₀ Z) c) : SSet.{u + 1})}
  (hS' : ∀ c, IsPositionSheaf hW (S' c))

include hP hA hend hT hS hS' in
/-- **Transport along an operator** is, at each output, the tensor product of the pullbacks of the
sheaves at its inputs followed by a given push-forward. -/
theorem exists_transport_comp
    {l : ∀ c, (Prestack.QCoh (outputPrestack hW f c) : SSet.{u + 1}) ⟶
      (Prestack.QCoh (positionPrestack hW (ComposableArrows.mk₀ Z) c) : SSet.{u + 1})}
    (hl : ∀ c, IsSheafPush (M c).toOutput (l c)) (c : Fin (π.obj Z).card) :
    ∃ x pr b t, IsPointwiseTensorOf (Prestack.qcohProj (outputPrestack hW f c))
        (fun i => S ((M c).input i) ≫ Prestack.underlyingPullback ((M c).toInput i)) x pr b t ∧
      AreNaturallyEquivalent (T ≫ S' c) (b ≫ l c) := by
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have := quasicategory_dgAlgebra k
  have := fun X : Prestack k =>
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) X
  have := hA.1
  have hQ : ∀ σ₀ : ComposableArrows O 0, Quasicategory (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) :=
    quasicategory_fibre (fullPartProj P)
  choose x pr b t ht using fun c => exists_isPointwiseTensorOf
    (Prestack.qcohProj (outputPrestack hW f c)) fun i =>
      (sectionsInto P (ComposableArrows.mk₀ Y)).ι ≫
        positionSheaf hW (ComposableArrows.mk₀ Y) ((M c).input i) ≫
          Prestack.underlyingPullback ((M c).toInput i)
  obtain ⟨G, hG, hGT⟩ := exists_carries_push hW M hA hend hl fun c => ⟨_, _, _, ht c⟩
  obtain ⟨δ, -, hδ⟩ := exists_inverse_toFullFibre hW hP (ComposableArrows.mk₀ Y)
  obtain ⟨x', pr', b', t', h'⟩ := exists_isPointwiseTensorOf
    (Prestack.qcohProj (outputPrestack hW f c)) fun i =>
      S ((M c).input i) ≫ Prestack.underlyingPullback ((M c).toInput i)
  refine ⟨x', pr', b', t', h', ?_⟩
  have h₁ : AreNaturallyEquivalent T (δ ≫ G ≫ toFullFibre P (ComposableArrows.mk₀ Z)) :=
    (carries_comp hT (𝟙 _)).unique hA ((hGT.precomp δ).of_source hδ.symm)
  have hi : ∀ i, AreNaturallyEquivalent (δ ≫ (sectionsInto P (ComposableArrows.mk₀ Y)).ι ≫
      positionSheaf hW (ComposableArrows.mk₀ Y) i) (S i) := fun i =>
    (hS i).areNaturallyEquivalent_inverse hW hδ
  have h₂ : AreNaturallyEquivalent (δ ≫ b c) b' :=
    ((ht c).comp_left δ).areNaturallyEquivalent h' fun i =>
      (hi ((M c).input i)).comp_right (Prestack.underlyingPullback ((M c).toInput i))
  have h₃ : (δ ≫ G) ≫ (sectionsInto P (ComposableArrows.mk₀ Z)).ι ≫
      positionSheaf hW (ComposableArrows.mk₀ Z) c = (δ ≫ b c) ≫ l c :=
    (congrArg (δ ≫ ·) (hG c)).trans (Category.assoc _ _ _).symm
  have h₄ := (hS' c).comp_left (δ ≫ G)
  rw [h₃] at h₄
  have h₅ := h₂.comp_right (l c)
  exact (h₁.comp_right (S' c)).trans (h₄.trans h₅)

include hP hA hend hM hT hS hS' in
/-- **Transport along an operator** pushes forward, at each output, the tensor product of the
pullbacks of the sheaves at its inputs. -/
theorem exists_transport_formula (c : Fin (π.obj Z).card) :
    ∃ l x pr b t, IsSheafPush (M c).toOutput l ∧
      IsPointwiseTensorOf (Prestack.qcohProj (outputPrestack hW f c))
        (fun i => S ((M c).input i) ≫ Prestack.underlyingPullback ((M c).toInput i)) x pr b t ∧
      AreNaturallyEquivalent (T ≫ S' c) (b ≫ l) := by
  choose l hl using fun c => exists_isSheafPush (hM c)
  obtain ⟨x, pr, b, t, ht, e⟩ := exists_transport_comp hW hP hA hend M hT hS hS' hl c
  exact ⟨l c, x, pr, b, t, hl c, ht, e⟩

end SatakeTheory

end
