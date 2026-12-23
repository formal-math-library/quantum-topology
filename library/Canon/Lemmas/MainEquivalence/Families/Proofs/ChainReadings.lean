import Canon.Lemmas.MainEquivalence.Families.Proofs.HomotopyReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadPositions

/-!
# Readings at objects with given images

Tuples of sections of a family are read at objects over one operation with their images.  If some of
the images are given chains, then the readings at tuples over these operations are the readings at
these chains.

## Main definitions and results

* `SatakeTheory.MainEquivalence.chainReadings`: the readings of a family at given chains.
* `SatakeTheory.MainEquivalence.moveBase_chainReadings`: they are natural.
* `SatakeTheory.MainEquivalence.homotopyReading_eq`: readings at chosen images are such readings.
* `SatakeTheory.MainEquivalence.ofEnds_homotopyReading`: readings at given images.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Sections SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Between

variable {O E : Type w} [Category.{0} O] [Category.{0} E] {π : O ⥤ FinPtd.{w}} {Ψ : E ⥤ O}
  {Θ : E ⥤ FinPtd.{w}} (ι : PositionEmbedding Θ (Ψ ⋙ π) (𝟭 FinPtd.{w})) {e₀ e₁ : E}
  (h₀ : IsInitial e₀) (h₁ : IsTerminal e₁) {r : Fin (π.obj (Ψ.obj e₁)).card}
  (hr : ∀ e s, InfinityCat.positionMap π (Ψ.map (h₁.from e)) (ι.toFun e s) = some r)

/-- The operation from the first tuple to the last one. -/
@[reducible] def endsOperation (r : Fin (π.obj (Ψ.obj e₁)).card) : Operation π :=
  ⟨Ψ.obj e₀, Ψ.obj e₁, Ψ.map (h₀.to e₁), r⟩

/-- The tuples of a category with a first and a last one, with some of their positions. -/
def RootTuple.ofEnds : E ⥤ RootTuple (endsOperation h₀ r) where
  obj e := ⟨(PartTuple.ofEmbedding ι ⋙ PartTuple.along (F := π) Ψ).obj e, Ψ.map (h₀.to e),
    Ψ.map (h₁.from e), (Ψ.map_comp _ _).symm.trans (congrArg Ψ.map (h₀.hom_ext _ _)), hr e⟩
  map f := ⟨(PartTuple.ofEmbedding ι ⋙ PartTuple.along (F := π) Ψ).map f,
    (Ψ.map_comp _ _).symm.trans (congrArg Ψ.map (h₀.hom_ext _ _)),
    (Ψ.map_comp _ _).symm.trans (congrArg Ψ.map (h₁.hom_ext _ _))⟩
  map_id e := RootTuple.Hom.ext
    ((PartTuple.ofEmbedding ι ⋙ PartTuple.along (F := π) Ψ).map_id e)
  map_comp f g := RootTuple.Hom.ext
    ((PartTuple.ofEmbedding ι ⋙ PartTuple.along (F := π) Ψ).map_comp f g)

/-- The operations between them. -/
def RootTuple.underEnds : KeptOperation ι ⥤ Under (endsOperation h₀ r) where
  obj τ := Under.mk (Y := (KeptOperation.toWhole ι ⋙ Operation.along Ψ π).obj τ)
    ⟨Ψ.map (h₀.to τ.src), Ψ.map (h₁.from τ.tgt), by
      refine (congrArg (_ ≫ ·) (Ψ.map_comp _ _).symm).trans ((Ψ.map_comp _ _).symm.trans ?_)
      exact congrArg Ψ.map (h₀.hom_ext _ _), hr _ _⟩
  map f := Under.homMk ((KeptOperation.toWhole ι ⋙ Operation.along Ψ π).map f)
    (Operation.Hom.ext ((Ψ.map_comp _ _).symm.trans (congrArg Ψ.map (h₀.hom_ext _ _)))
      ((Ψ.map_comp _ _).symm.trans (congrArg Ψ.map (h₁.hom_ext _ _))))

end Between

section Chains

variable {k : Type u} [Field k] [CharZero k] {O E E' : Type (u + 1)} [Category.{0} O]
  [Category.{0} E] [Category.{0} E'] {π : O ⥤ FinPtd.{u + 1}} {C Q : Type (u + 1)} [Category.{u} C]
  [Category.{u} Q] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {q : Q ⥤ Operation π × CommAlgCat.{u} k} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  {m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)} (hm : m ≫ correspondenceFamily.proj _ _ _ = α) {Ψ : E ⥤ O}
  {Θ : E ⥤ FinPtd.{u + 1}} (ι : PositionEmbedding Θ (Ψ ⋙ π) (𝟭 FinPtd.{u + 1}))
  {P P' : ClassicalPrestack k} {Φ : KeptOperation ι × P.obj ⥤ C}
  (hΦ : Φ ⋙ p = (KeptOperation.toWhole ι ⋙ Operation.along Ψ π).prod P.p)

/-- **The readings of a family at given chains** over the operations between some tuples. -/
@[reducible] def chainReadings : BaseChange Ψ (indexFunctor α) ⥤
    ((truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory :=
  readPositions hm ι (chainPoints_operation hc hΦ) (chainPoints_algebra hc hΦ) hα

/-- **They are natural** in the tuples and in the chains. -/
theorem moveBase_chainReadings (G : E' ⥤ E) (t : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)
    {Φ' : KeptOperation (ι.along G) × P'.obj ⥤ C}
    (hΦ' : Φ' ⋙ p = (KeptOperation.toWhole (ι.along G) ⋙ Operation.along (G ⋙ Ψ) π).prod P'.p)
    (h : (KeptOperation.along ι G).prod t.toFunctor ⋙ Φ = Φ') :
    moveBase (indexFunctor α) G rfl ⋙ chainReadings hc hα hm ι hΦ ⋙
        mapHo (pullValues (deRhamMap t)) = chainReadings hc hα hm (ι.along G) hΦ' := by
  have h₁ : ((KeptOperation.along ι G).prod (𝟭 P.obj) ⋙ Φ) ⋙ p =
      (KeptOperation.toWhole (ι.along G) ⋙ Operation.along (G ⋙ Ψ) π).prod P.p :=
    congrArg ((KeptOperation.along ι G).prod (𝟭 P.obj) ⋙ ·) hΦ
  have e₁ := map_chainPoints hc hΦ (KeptOperation.along ι G) (BasedFunctor.id _) h₁ rfl rfl
  have e₂ := map_chainPoints hc h₁ (𝟭 _) t hΦ' rfl h
  have r₁ := moveBase_readPositions hm ι (chainPoints_operation hc hΦ) (chainPoints_algebra hc hΦ)
    hα G (chainPoints_operation hc h₁) (chainPoints_algebra hc h₁) (t := 𝟙 _) (by
      have e : Prestack.dgPointsMap (deRhamMap (BasedFunctor.id P.toBasedCategory)) = 𝟙 _ :=
        Prestack.dgPointsMap_id _
      rw [Prestack.dgPointsMap_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← e₁, e,
        MonoidalCategory.tensorHom_id])
  have r₂ := moveBase_readPositions hm (ι.along G) (chainPoints_operation hc hΦ')
    (chainPoints_algebra hc hΦ') hα (𝟭 E') (chainPoints_operation hc h₁) (chainPoints_algebra hc h₁)
      (t := deRhamMap t) ((Category.id_comp _).trans (e₂.symm.trans
        (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom _ _))))
  refine (congrArg (· ⋙ mapHo (pullValues (deRhamMap t))) r₁).trans ((Functor.assoc _ _ _).trans
    ((congrArg (_ ⋙ ·) (pullValues_comp (Category.comp_id (deRhamMap t)))).trans r₂.symm))

variable {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q)

/-- The images of objects over `ρ` at the operations to its output. -/
@[reducible] def rootChains (F : Q ⥤ C) (ρ : Operation π) :
    KeptOperation (RootTuple.positions ρ) × (imagedPrestack q hlift hfac ρ).obj ⥤ C :=
  (RootTuple.toUnder ρ).prod (𝟭 _) ⋙ chainImages (hlift := hlift) (hfac := hfac) (F := F) ρ

omit [CharZero k] in
include hF in
theorem rootChains_comp (ρ : Operation π) : rootChains (hlift := hlift) (hfac := hfac) F ρ ⋙ p =
    (KeptOperation.toWhole (RootTuple.positions ρ) ⋙ Operation.along (RootTuple.operator ρ) π).prod
      (imagedPrestack q hlift hfac ρ).p :=
  congrArg ((RootTuple.toUnder ρ).prod (𝟭 _) ⋙ ·) (chainImages_comp hF ρ)

/-- **Readings at chosen images** are readings at chains. -/
theorem homotopyReading_eq (ρ : Operation π) :
    homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm ρ =
      chainReadings hc hα hm (RootTuple.positions ρ) (rootChains_comp hF ρ) := by
  have e := map_chainPoints hc (chainImages_comp (hlift := hlift) (hfac := hfac) hF ρ)
    (RootTuple.toUnder ρ) (BasedFunctor.id _) (rootChains_comp hF ρ) rfl rfl
  refine congrArg (fun r => baseChangeHo _ hα ⋙ mapHo (_ ≫ r))
    (correspondenceFamily.span_congr _ _ _ _ _ ?_ _ _)
  have e' : Prestack.dgPointsMap (deRhamMap (BasedFunctor.id
      (imagedPrestack q hlift hfac ρ).toBasedCategory)) = 𝟙 _ := Prestack.dgPointsMap_id _
  rw [rootTuplePoints, imagedFamily, partialPoints, ← e, e', comp_lift_assoc, lift_map_assoc,
    lift_fst, lift_snd, Category.comp_id]

variable {e₀ e₁ : E} (h₀ : IsInitial e₀) (h₁ : IsTerminal e₁) {r : Fin (π.obj (Ψ.obj e₁)).card}
  (hr : ∀ e s, InfinityCat.positionMap π (Ψ.map (h₁.from e)) (ι.toFun e s) = some r)

/-- **The readings at given images.** -/
theorem ofEnds_homotopyReading (t : P.toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (endsOperation h₀ r)).toBasedCategory)
    (h : (RootTuple.underEnds ι h₀ h₁ hr).prod t.toFunctor ⋙
      chainImages (hlift := hlift) (hfac := hfac) (F := F) _ = Φ) :
    moveBase (indexFunctor α) (RootTuple.ofEnds ι h₀ h₁ hr) rfl ⋙
        homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm (endsOperation h₀ r) ⋙
          mapHo (pullValues (deRhamMap t)) = chainReadings hc hα hm ι hΦ := by
  rw [homotopyReading_eq]
  exact moveBase_chainReadings hc hα hm (RootTuple.positions _) (rootChains_comp hF _)
    (RootTuple.ofEnds ι h₀ h₁ hr) t hΦ h

end Chains

end SatakeTheory.MainEquivalence

end
