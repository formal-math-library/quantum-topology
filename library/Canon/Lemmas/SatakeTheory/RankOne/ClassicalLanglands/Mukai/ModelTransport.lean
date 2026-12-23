import Canon.Lemmas.ClassicalLanglands.SchemeFamily
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatFamily.Transports

/-!
# The K-flat model of derived pullback and derived tensor product

In every family of derived categories of quasi-coherent sheaves, the family's map restricts to a
localisation of the K-flat complexes on each scheme at the quasi-isomorphisms.  After it, every
derived pullback is the inverse image of K-flat complexes and every derived tensor product is
their tensor product.

## Main definitions and results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.modelLocalization`: the localisation of a scheme.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.pairLocalization`: the localisation of pairs.
* `AlgebraicGeometry.Scheme.IsFamilyPullback.areNaturallyEquivalent_modelLocalization`: derived
  pullback on K-flat complexes.
* `AlgebraicGeometry.Scheme.IsFamilyTensor.areNaturallyEquivalent_modelLocalization`: derived
  tensor product on K-flat complexes.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}

namespace IsDerivedQCohFamily

variable (h : IsDerivedQCohFamily P L q)

include h

/-- The derived category of a scheme in a family is a quasicategory. -/
theorem quasicategory_derivedQCoh (X : P.FullSubcategory) :
    Quasicategory (familyValue q X : SSet.{u + 1}) :=
  have := h.isCoCartesianFibration.1
  quasicategory_fibre q _

/-- The map of the family on the K-flat complexes on one scheme. -/
def modelLocalization (X : P.FullSubcategory) :
    nerve (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ (familyValue q X : SSet.{u + 1}) :=
  nerveMap (KFlatTuple.fibreFunctor X) ≫
    fibreLift h.comp_proj ((op X, FinPtd.of 1) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})

/-- The localisation of a scheme is the restriction of the family's map to tuples of length
one. -/
theorem modelLocalization_ι (X : P.FullSubcategory) :
    h.modelLocalization X ≫ (familyValue q X).ι = nerveMap (KFlatTuple.single X) ≫ L := by
  refine (Category.assoc _ _ _).trans ((congrArg (nerveMap (KFlatTuple.fibreFunctor X) ≫ ·)
    (fibreLift_ι h.comp_proj _)).trans ?_)
  rfl

/-- **The family localises the K-flat complexes on each scheme at the quasi-isomorphisms.** -/
theorem isLocalizationAt_modelLocalization (X : P.FullSubcategory) :
    IsLocalizationAt (nerveEdges (kFlatQuasiIso X.obj.left)) (h.modelLocalization X) := by
  have : Quasicategory E := h.isLocalization.1
  have := h.quasicategory_derivedQCoh X
  let i : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} := (op X, FinPtd.of 1)
  have hW := KFlatTuple.isStableVertical_verticalQuasiIso (P := P)
  have hl := isLocalizationAt_fibreLift (fun A _ f => KFlatTuple.exists_isStronglyCocartesian A f)
    hW h.comp_proj ((KFlatTuple.isLocalizationAt_verticalQuasiIso_iff P L).2 h.isLocalization) i
  have : Quasicategory (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) :=
    h.quasicategory_derivedQCoh X
  let F := KFlatTuple.fibreFunctor (P := P) X
  let e := F.asEquivalence
  have hF := KFlatTuple.verticalQuasiIso_fibreFunctor_map_iff (P := P) (X := X)
  have hiso : ∀ {a b : (KFlatTuple.proj.{u} (P := P)).Fiber i} (f : a ⟶ b) [IsIso f],
      KFlatTuple.verticalQuasiIso P f.1 := fun {a b} f hf => by
    have : IsIso f.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map f))
    refine hW.iso f.1 ?_
    obtain ⟨a, ha⟩ := a
    have := f.2
    exact ha.symm ▸ this
  refine isLocalizationAt_nerveMap_comp_of_deformation hl F e.inverse
    (fun K K' φ hφ => (hF φ).2 hφ) (fun a b f hf => (hF _).1 ?_) e.unit (fun K => ?_) e.counitInv
    fun a => hiso (e.counitInv.app a)
  · change KFlatTuple.verticalQuasiIso P (F.map (e.inverse.map f)).1
    rw [show F.map (e.inverse.map f) = e.counit.app a ≫ f ≫ e.counitInv.app b from
      e.fun_inv_map a b f]
    exact hW.comp _ _ (hiso (e.counit.app a)) (hW.comp f.1 _ hf (hiso (e.counitInv.app b)))
  · change QuasiIso (e.unit.app K).hom
    have : IsIso (e.unit.app K).hom :=
      inferInstanceAs (IsIso ((isKFlatQuasicoherent X.obj.left).ι.map (e.unit.app K)))
    infer_instance

/-- A natural strongly coCartesian morphism of tuples computes the transports along its edge. -/
theorem areNaturallyEquivalent_transport {C : Type (u + 1)} [Category.{u} C]
    {i j : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}} {φ : i ⟶ j}
    (a : C ⥤ (KFlatTuple.proj.{u} (P := P)).Fiber i)
    (b : C ⥤ (KFlatTuple.proj.{u} (P := P)).Fiber j)
    (η : a ⋙ Functor.Fiber.fiberInclusion ⟶ b ⋙ Functor.Fiber.fiberInclusion)
    (hη : ∀ c, (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian φ (η.app c))
    {F : (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm j)}
    (hF : IsAssociatedFunctor q (nerve.edgeMk φ) F) :
    AreNaturallyEquivalent ((nerveMap a ≫ fibreLift h.comp_proj i) ≫ F)
      (nerveMap b ≫ fibreLift h.comp_proj j) := by
  have : Quasicategory E := h.isLocalization.1
  exact IsAssociatedFunctor.areNaturallyEquivalent_nerveMap_comp.{u, u + 1} (η := η)
    h.isCoCartesianFibration (𝟙 _) (h.comp_proj.trans (Category.comp_id _).symm)
    (fun θ hθ => isCoCartesianEdge_app_mk₁
      (fun A _ f => KFlatTuple.exists_isStronglyCocartesian A f)
      KFlatTuple.isStableVertical_verticalQuasiIso h.comp_proj
      ((KFlatTuple.isLocalizationAt_verticalQuasiIso_iff P L).2 h.isLocalization) θ hθ)
    hη rfl (fibreLift_ι h.comp_proj i) (fibreLift_ι h.comp_proj j) hF

/-- Transports along a natural strongly coCartesian morphism into a composite. -/
theorem areNaturallyEquivalent_transport₂ {C D K : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] [Category.{u} K] {i j : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}} {φ : i ⟶ j}
    (a : C ⥤ (KFlatTuple.proj.{u} (P := P)).Fiber i) (A : C ⥤ D) (B : D ⥤ K)
    (G : K ⥤ (KFlatTuple.proj.{u} (P := P)).Fiber j)
    (η : a ⋙ Functor.Fiber.fiberInclusion ⟶ A ⋙ B ⋙ G ⋙ Functor.Fiber.fiberInclusion)
    (hη : ∀ c, (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian φ (η.app c))
    {F : (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm j)}
    (hF : IsAssociatedFunctor q (nerve.edgeMk φ) F) :
    AreNaturallyEquivalent ((nerveMap a ≫ fibreLift h.comp_proj i) ≫ F)
      (nerveMap (A ⋙ B) ≫ nerveMap G ≫ fibreLift h.comp_proj j) :=
  h.areNaturallyEquivalent_transport a ((A ⋙ B) ⋙ G) η hη hF

end IsDerivedQCohFamily

/-- **Derived pullback on K-flat complexes is the inverse image.** -/
theorem IsFamilyPullback.areNaturallyEquivalent_modelLocalization {X Y : P.FullSubcategory}
    {f : Y ⟶ X} {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y}
    (hF : IsFamilyPullback q f F) (h : IsDerivedQCohFamily P L q) :
    AreNaturallyEquivalent (h.modelLocalization X ≫ F)
      (nerveMap (kFlatPullback f.hom.left) ≫ h.modelLocalization Y) :=
  h.areNaturallyEquivalent_transport (KFlatTuple.fibreFunctor X)
    (kFlatPullback f.hom.left ⋙ KFlatTuple.fibreFunctor Y) (KFlatTuple.pullbackTrans f)
    (KFlatTuple.isStronglyCocartesian_pullbackTrans_app f) hF

/-- The localisation of the first and second complex of a pair. -/
abbrev IsDerivedQCohFamily.pairLocalization (h : IsDerivedQCohFamily P L q)
    (X : P.FullSubcategory) :
    nerve ((isKFlatQuasicoherent X.obj.left).FullSubcategory ×
        (isKFlatQuasicoherent X.obj.left).FullSubcategory) ⟶
      (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) :=
  lift
    (nerveMap (CategoryTheory.Prod.fst (isKFlatQuasicoherent X.obj.left).FullSubcategory
      (isKFlatQuasicoherent X.obj.left).FullSubcategory) ≫ h.modelLocalization X)
    (nerveMap (CategoryTheory.Prod.snd (isKFlatQuasicoherent X.obj.left).FullSubcategory
      (isKFlatQuasicoherent X.obj.left).FullSubcategory) ≫ h.modelLocalization X)

/-- An exchange of a pair functor with a tensor product, on an abstract category. -/
theorem areNaturallyEquivalent_of_restrict_pairs {K : Type (u + 1)} [Category.{u} K]
    (t : K × K ⥤ K) {D D₂ : SSet.{u + 1}} [Quasicategory D] {loc : nerve K ⟶ D}
    {l₂ : nerve (Fin 2 → K) ⟶ D₂} {G : Fin 2 → (D₂ ⟶ D)} {T : D ⊗ D ⟶ D} {F : D₂ ⟶ D}
    (hFG : AreNaturallyEquivalent F (lift (G 0) (G 1) ≫ T))
    (hG : ∀ i, AreNaturallyEquivalent (l₂ ≫ G i) (nerveMap (Pi.eval (fun _ => K) i) ≫ loc))
    (hF : AreNaturallyEquivalent (l₂ ≫ F)
      (nerveMap ((Pi.eval (fun _ : Fin 2 => K) 0).prod' (Pi.eval (fun _ : Fin 2 => K) 1) ⋙ t) ≫
        loc)) :
    AreNaturallyEquivalent
      (lift (nerveMap (CategoryTheory.Prod.fst K K) ≫ loc)
        (nerveMap (CategoryTheory.Prod.snd K K) ≫ loc) ≫ T)
      (nerveMap t ≫ loc) := by
  let pairs : K × K ⥤ (Fin 2 → K) :=
    Functor.pi' (Fin.cons (CategoryTheory.Prod.fst K K) fun _ => CategoryTheory.Prod.snd K K)
  have key := ((hFG.comp_left l₂).symm.trans hF).comp_left (nerveMap pairs)
  have hlift : AreNaturallyEquivalent
      (lift (nerveMap (Pi.eval (fun _ => K) 0) ≫ loc) (nerveMap (Pi.eval (fun _ => K) 1) ≫ loc))
      (l₂ ≫ lift (G 0) (G 1)) := by
    rw [comp_lift]
    exact Operators.areNaturallyEquivalent_lift (hG 0).symm (hG 1).symm
  have := ((hlift.comp_right T).comp_left (nerveMap pairs))
  rw [Category.assoc] at this
  have := this.trans key
  rw [← Category.assoc, comp_lift] at this
  exact this

/-- **Derived tensor product on K-flat complexes is their tensor product.** -/
theorem IsFamilyTensor.areNaturallyEquivalent_modelLocalization {X : P.FullSubcategory}
    {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (hT : IsFamilyTensor q X T) (h : IsDerivedQCohFamily P L q) :
    AreNaturallyEquivalent
      (h.pairLocalization X ≫ T)
      (nerveMap (kFlatTensor X.obj.left) ≫ h.modelLocalization X) := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨F, G, hF, hG, hFG⟩ := hT
  let K := (isKFlatQuasicoherent X.obj.left).FullSubcategory
  let l₂ := nerveMap (KFlatTuple.tupleFunctor X 2) ≫
    fibreLift h.comp_proj ((op X, FinPtd.of 2) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})
  let ev (i : Fin 2) : (Fin 2 → K) ⥤ K := Pi.eval (fun _ => K) i
  have hGi : ∀ i, AreNaturallyEquivalent (l₂ ≫ G i) (nerveMap (ev i) ≫ h.modelLocalization X) :=
    fun i => h.areNaturallyEquivalent_transport (KFlatTuple.tupleFunctor X 2)
      (ev i ⋙ KFlatTuple.fibreFunctor X) (KFlatTuple.slotTrans X 2 i)
      (fun c => KFlatTuple.isStronglyCocartesian_slot c i) (hG i)
  have hF' : AreNaturallyEquivalent (l₂ ≫ F)
      (nerveMap ((ev 0).prod' (ev 1) ⋙ kFlatTensor X.obj.left) ≫ h.modelLocalization X) :=
    h.areNaturallyEquivalent_transport₂ (KFlatTuple.tupleFunctor X 2) ((ev 0).prod' (ev 1))
      (kFlatTensor X.obj.left) (KFlatTuple.fibreFunctor X)
      (KFlatTuple.tensorTrans X) KFlatTuple.isStronglyCocartesian_tensorTrans_app hF
  exact areNaturallyEquivalent_of_restrict_pairs (kFlatTensor X.obj.left) hFG hGi hF'

/-- The localisation of pairs is the product of two localisations. -/
theorem IsDerivedQCohFamily.pairLocalization_eq (h : IsDerivedQCohFamily P L q)
    (X : P.FullSubcategory) :
    h.pairLocalization X =
      lift
        (nerveMap (CategoryTheory.Prod.fst (isKFlatQuasicoherent X.obj.left).FullSubcategory
          (isKFlatQuasicoherent X.obj.left).FullSubcategory))
        (nerveMap (CategoryTheory.Prod.snd (isKFlatQuasicoherent X.obj.left).FullSubcategory
          (isKFlatQuasicoherent X.obj.left).FullSubcategory)) ≫
        (h.modelLocalization X ⊗ₘ h.modelLocalization X) :=
  (lift_map _ _ _ _).symm

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

end
