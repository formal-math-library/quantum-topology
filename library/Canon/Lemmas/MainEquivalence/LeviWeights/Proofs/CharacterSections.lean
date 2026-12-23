import Canon.Lemmas.SatakeTheory.Unique.Proofs.LoopValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionValues

/-!
# Sections of the sheaf of a character

Let a prestack map to the classifying stack of a diagonalisable group. The values of the sheaf of a
character at a family of trivial torsors are scalars, and a map in the family moves them by the
value of the character at its element. So it moves the value of each section in this way to itself.

## Main results

* `SatakeTheory.MainEquivalence.exists_characterClass`: the classes of the character.
* `SatakeTheory.MainEquivalence.exists_sectionScalar`: values of sections.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors LanglandsStatement
  DerivedGeometry.ComoduleTuple LanglandsSpectral.LineBundleMaps SatakeTheory.RepValue
open LanglandsTheory (pairPushClass)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- A map of the homology of single modules along an endomorphism is that of a map of pairs. -/
theorem exists_pairPushClass_eq {C : Type (u + 1)} [Category.{u} C]
    {F : nerve C ⟶ (singleModules k : SSet.{u + 1})} {a : C} (h : a ⟶ a) {X : SemifreePair k}
    (hX : SemifreePair.ofVertex (F.app _ (nerveEquiv.symm a)) = X) :
    ∃ (θ : ((singleHomologyIn k 0).obj ((hoDiagram F).obj a)).module ≃+
        X.module.toDGModule.homology 0) (t : X ⟶ X),
      SemifreePair.edge t = (F.app (op ⦋1⦌) (ComposableArrows.mk₁ h)).1 ∧
        ∀ y, θ (((singleHomologyIn k 0).map ((hoDiagram F).map h)).map y) =
          pairPushClass t (θ y) := by
  subst hX
  have e := HomotopyCategory.lift_map_homMk
    (V := (truncation 2).obj (singleModules k : SSet.{u + 1}))
    (fun v => (SemifreePair.ofVertex v).ringHomologyIn 0)
    (fun e => SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
    (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
    (fun h => ringHomologyMap_edgeMap_comp (SSet.Edge.CompStruct.ofTruncated h))
    ((nerve.edgeMk h).map F).toTruncated
  exact ⟨AddEquiv.refl _, _, SemifreePair.edge_edgeMap ((nerve.edgeMk h).map F),
    fun c => congrArg (fun φ => RingModule.Hom.map φ c) e⟩

variable {X : Type} [AddCommGroup X]

/-- **The classes of a character at the trivial torsors** are the scalars, on which a map of torsors
acts by the value of the character at its element. -/
theorem exists_characterClass {χ : X} {V : FDComod.{u, u} k (AddMonoidAlgebra k X)}
    (hV : (degreeZero V).IsWeightLine χ) :
    ∃ θ : ∀ a : TrivialTorsors k (AddMonoidAlgebra k X),
      (valuePair V a).module.toDGModule.homology 0 ≃+ a.base,
      ∀ {a b : TrivialTorsors k (AddMonoidAlgebra k X)} {h : a ⟶ b}
        {t : valuePair V a ⟶ valuePair V b}, SemifreePair.edge t =
          (torsorModules (single (degreeZero V))).app (op ⦋1⦌) (ComposableArrows.mk₁ h) →
        ∀ c, θ b (pairPushClass t c) =
          h.base.hom (θ a c) * (characterValue χ b.base h.elem : b.base) := by
  obtain ⟨-, v, -, hv, hs, hc⟩ := hV
  let β : Module.Basis (Σ n, (degreeZero V).IndexIn n) k V.carrier := (degreeZero V).adaptedBasis
  have := FiniteDimensional.fintypeBasisIndex β
  have h₁ : Fintype.card (Σ n, (degreeZero V).IndexIn n) = 1 :=
    (Module.finrank_eq_card_basis β).symm.trans ((finrank_eq_one_iff_of_nonzero v hv).2 hs)
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h₁
  let : Unique (Σ n, (degreeZero V).IndexIn n) := ⟨⟨i⟩, hi⟩
  have hβ : V.coact (β i) = β i ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k) := by
    obtain ⟨c, hci⟩ := Submodule.mem_span_singleton.1 (hs.symm ▸ Submodule.mem_top : β i ∈ _)
    rw [← hci, map_smul, ← TensorProduct.smul_tmul']
    exact congrArg (c • ·) hc
  have hx (R : CommAlgCat.{u} k) : (degreeZero V).toExtension R (β i) = Finsupp.single i (1 : R) :=
    ComoduleComplex.toExtension_adaptedBasis (S := R) i
  let θ (a : TrivialTorsors k (AddMonoidAlgebra k X)) :
      (valuePair V a).module.toDGModule.homology 0 ≃+ a.base :=
    (AddEquiv.ofBijective (valueClass V a) (bijective_valueClass V a)).trans
      (Finsupp.uniqueAddEquiv (M := a.base) i)
  refine ⟨θ, fun {a b h t} ht c => ?_⟩
  have hs (a : TrivialTorsors k (AddMonoidAlgebra k X)) (ρ : (valuePair V a).alg.1.zeroHomology)
      (c : (valuePair V a).module.toDGModule.homology 0) :
      θ a (ρ • c) = valueScalars V a ρ * θ a c :=
    congrArg (fun f : (Σ n, (degreeZero V).IndexIn n) →₀ a.base => f i) (valueClass_smul V a ρ c)
  have h₁ : θ a (vectorClass V a (β i)) = 1 :=
    (congrArg (fun f : (Σ n, (degreeZero V).IndexIn n) →₀ a.base => f i)
      ((valueClass_vectorClass V a (β i)).trans (hx a.base))).trans Finsupp.single_eq_same
  have h₂ : θ b (pairPushClass t (vectorClass V a (β i))) =
      (characterValue χ b.base h.elem : b.base) := by
    refine (congrArg (fun f : (Σ n, (degreeZero V).IndexIn n) →₀ b.base => f i)
      ((valueClass_pairPushClass V ht (β i)).trans
        (congrArg ((degreeZero V).evalTensor (pointHom h)) hβ))).trans ?_
    rw [ComoduleComplex.evalTensor_tmul, hx]
    refine Eq.trans ?_ (mul_one _)
    exact (Finsupp.smul_apply _ _ _).trans (congrArg _ Finsupp.single_eq_same)
  obtain ⟨r, rfl⟩ : ∃ r, (valueScalars V a).symm r • vectorClass V a (β i) = c :=
    ⟨θ a c, (θ a).injective (by rw [hs, h₁, AlgEquiv.apply_symm_apply, mul_one])⟩
  rw [map_smulₛₗ, hs, hs, h₁, h₂, mul_one, AlgEquiv.apply_symm_apply]
  exact congrArg (· * _) ((congrArg (valueScalars V b) (zeroHomologyMap_of_edge V ht _)).trans
    (AlgEquiv.apply_symm_apply _ _))

/-- Isomorphic modules have the same elements. -/
def elementsEquiv {M N : RingModule k} (e : M ≅ N) : M.module ≃+ N.module where
  toFun := e.hom.map
  invFun := e.inv.map
  left_inv := fun c => congrArg (fun φ => RingModule.Hom.map φ c) e.hom_inv_id
  right_inv := fun c => congrArg (fun φ => RingModule.Hom.map φ c) e.inv_hom_id
  map_add' := map_add _

open CoarseFunctor

variable {Y Z : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k X) ⟶ Z.obj}

/-- The values of sections of a sheaf that is a representation at a family of trivial torsors. -/
theorem exists_representationValue {V : FDComod.{u, u} k (AddMonoidAlgebra k X)}
    {L : StableHomotopy (isStableCategory_qcoh Z)}
    (hL : IsRepresentationClass η (degreeZero V) (sheafClass L.as.as)) {f : Y ⟶ Z}
    {Q : Type (u + 1)} [Category.{u} Q] {τ : Q ⥤ TrivialTorsors k (AddMonoidAlgebra k X)}
    {x : nerve Q ⟶ Y.points} (hx : x ≫ Hom.points f = nerveMap τ ≫ η.left)
    {s : nerve Q ⟶ (dgPoints Y : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap τ ≫ nerveMap (toBase k _)) x s) :
    Nonempty (hoDiagram s ⋙ sheafPointHomology ((hoPull f).obj L).as.as ≅
      τ ⋙ hoDiagram (singleTorsorModules V) ⋙ singleHomologyIn k 0) := by
  have := LanglandsTheory.quasicategory_singleModules (k := k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  obtain ⟨s', L', hs', hL', hm⟩ := hL
  let K : (QCoh Y : SSet.{u + 1}) _⦋0⦌ := (underlyingPullback f).app _ L.as.as
  have h₁ : AreNaturallyEquivalent (s ≫ sheafSingle K) (nerveMap τ ≫ singleTorsorModules V) := by
    have hf : AreNaturallyEquivalentOver (dgPoints.algebra Z) (s ≫ dgPointsMap f)
        (nerveMap τ ≫ s') :=
      ((hs.comp_right f).areNaturallyEquivalentOver_iff (hs'.comp_left (nerveMap τ))).1 (by
        have := Z.property.innerFibration
        rw [hx]
        exact CatTransfer.areNaturallyEquivalentOver_rfl _)
    have hK : sectionMap Y K = dgPointsMap f ≫ sectionMap Z L.as.as := sectionMap_pullback _ _
    refine areNaturallyEquivalent_singleModules ?_
    rw [Category.assoc, Category.assoc, sheafSingle, singleTorsorModules, Subcomplex.lift_ι,
      Subcomplex.lift_ι, hK, ← Category.assoc]
    refine CatTransfer.areNaturallyEquivalentOver_trans hp
      (hf.comp_of_comm (sectionMap Z L.as.as) (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
        ((sectionMap_proj _).trans ?_)) ?_
    · rw [comp_lift, Category.comp_id, SSet.comp_const]
    refine (congrArg (AreNaturallyEquivalentOver _ · _) (Category.assoc _ _ _)).mpr ?_
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _
      (CatTransfer.areNaturallyEquivalentOver_trans hp
        (CatTransfer.areNaturallyEquivalentOver_comp_left s'
          (areNaturallyEquivalentOver_sectionMap hL'.symm)) hm)
  obtain ⟨γ⟩ := h₁.nonempty_iso_hoFunctor
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft nerveToHo
    (eqToIso (mapHomotopyCategory_comp s (sheafSingle K)).symm ≪≫ γ) ≪≫
    eqToIso (comp_nerveToHo_map τ (singleTorsorModules V)).symm) (singleHomologyIn k 0)⟩

/-- **Values of sections of the sheaf of a character** are scalars that are moved by the value of
the character. -/
theorem exists_sectionScalar {χ : X} {V : FDComod.{u, u} k (AddMonoidAlgebra k X)}
    (hV : (degreeZero V).IsWeightLine χ) {L : StableHomotopy (isStableCategory_qcoh Z)}
    (hL : IsRepresentationClass η (degreeZero V) (sheafClass L.as.as)) {f : Y ⟶ Z}
    {Q : Type (u + 1)} [Category.{u} Q] {τ : Q ⥤ TrivialTorsors k (AddMonoidAlgebra k X)}
    {x : nerve Q ⟶ Y.points} (hx : x ≫ Hom.points f = nerveMap τ ≫ η.left)
    {s : nerve Q ⟶ (dgPoints Y : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap τ ≫ nerveMap (toBase k _)) x s) {q : Q} (m : q ⟶ q) :
    ∃ θ : (sheafValue ((hoPull f).obj L) (s.app _ (nerveEquiv.symm q))).module ≃+ (τ.obj q).base,
      ∀ c : unitObject Y ⟶ (hoPull f).obj L, θ (sectionValue _ _ c) =
        (τ.map m).base.hom (θ (sectionValue _ _ c)) *
          (characterValue χ (τ.obj q).base (τ.map m).elem : (τ.obj q).base) := by
  obtain ⟨e⟩ := exists_representationValue hL hx hs
  obtain ⟨θ, t, ht, hθ⟩ := exists_pairPushClass_eq (F := singleTorsorModules V) (τ.map m)
    (ofVertex_singleTorsorModules V (τ.obj q))
  obtain ⟨σ, hσ⟩ := exists_characterClass hV
  refine ⟨(elementsEquiv (e.app q)).trans (θ.trans (σ _)), fun c => ?_⟩
  let y := sectionValue ((hoPull f).obj L) (s.app _ (nerveEquiv.symm q)) c
  have h₁ : ((hoDiagram s ⋙ sheafPointHomology ((hoPull f).obj L).as.as).map m).map y = y :=
    sheafValueMap_sectionValue _ ((nerve.edgeMk m).map s) c
  have h₂ := congrArg (fun φ => RingModule.Hom.map φ y) (e.hom.naturality m)
  have h₃ : ((singleHomologyIn k 0).map ((hoDiagram (singleTorsorModules V)).map (τ.map m))).map
      (elementsEquiv (e.app q) y) = elementsEquiv (e.app q) y :=
    h₂.symm.trans (congrArg (e.hom.app q).map h₁)
  have h₄ := (hθ _).symm.trans (congrArg θ h₃)
  exact (congrArg (σ _) h₄).symm.trans (hσ ht _)

end SatakeTheory.MainEquivalence

end
