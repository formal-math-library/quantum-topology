import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ChainEmbedding
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClosedLifts

/-!
# Outer parts of chains of modifications

The chains of modifications over an operation map to those over the part at its output.  For a
reductive group this map is faithful and universally left adjointable, and finitely many functions
decide whether a map of outer parts comes from a map of chains.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_chainTransport`
* `MainEquivalence.hasClosedLifts_chainTransport`
* `MainEquivalence.chainTransport_map_injective`
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry InfinityCat
open LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.PointsDescend (InputSet)
open FactorisationOperation (colour)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence

/-- A map of images comes from a map of points if there is an initial one over the same base. -/
private theorem exists_map_eq_of_initial {k : Type u} [CommRing k] {C D : ClassicalPrestack k}
    {U : C.toBasedCategory ⥤ᵇ D.toBasedCategory} {x a z : C.obj} {γ : U.obj x ⟶ U.obj a}
    (hγ : IsIso (D.p.map γ)) {l : a ⟶ x} (hl : γ ≫ U.map l = 𝟙 _) {f : a ⟶ z}
    {m : U.obj x ⟶ U.obj z} (hf : γ ≫ U.map f = m) : ∃ f, U.map f = m := by
  have h : γ ≫ U.map l ≫ m = γ ≫ U.map f := by rw [reassoc_of% hl, hf]
  obtain ⟨f', hf', -⟩ := exists_map_eq_of_comp (G := U) l f (point_ext_of_comp γ
    ((cancel_epi (D.p.map γ)).1 (by rw [← D.p.map_comp, h, D.p.map_comp])) h)
  exact ⟨f', hf'⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g}

include hH in
/-- **Every reduced chain over an operation receives one over a reduced algebra of finite type.** -/
theorem exists_chainFibre_descend {σ : FactorisationOperation.{u + 1}} (x : ChainFibre k H X σ)
    (hx : _root_.IsReduced x.1.algebra) :
    ∃ v : ChainFibre k H X σ, Nonempty (v ⟶ x) ∧ Algebra.FiniteType k v.1.algebra ∧
      _root_.IsReduced v.1.algebra := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨C, f, hop, hf, hC, hi⟩ := exists_chainPoint_descend hμ x.1
  refine ⟨⟨C, hop.trans x.2⟩, ⟨⟨f, IsHomLift.of_fac' _ _ _ (hop.trans x.2) x.2 ?_⟩⟩, hC,
    isReduced_of_injective f.map.hom hi⟩
  change f.operation = _
  rw [hf]
  simp

variable (ρ : FactorisationOperation.{u + 1})

include hH in
/-- **The map of chains to their outer parts is universally left adjointable.** -/
theorem isUniversallyLeftAdjointable_chainTransport :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine isUniversallyLeftAdjointable_deRhamMap_of_slices _ fun x hx => ?_
  obtain ⟨v, hvx, hv, hv'⟩ := exists_chainFibre_descend hH x hx
  refine ⟨v, hvx, ?_⟩
  by_cases hρ : (colour ρ).isHecke = true
  · exact isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_sliceParams (chainBase k H X) hC hC'
      (toOutputPart ρ) v
      (isUniversallyLeftAdjointable_deRhamMap_sliceParams_of_isHecke hρ v hH hv hv')
  · exact isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_not_isHecke hC hC' hρ v hv hv'

include hH in
/-- **Finitely many functions decide whether a map of outer parts comes from one of chains.** -/
theorem hasClosedLifts_chainTransport :
    HasClosedLifts (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) := by
  classical
  by_cases hρ : (colour ρ).isHecke = true
  · obtain ⟨K⟩ := hH.nonempty_matrixModel
    refine hasClosedLifts_of_classified (exists_chainFibre_descend hH) fun v hv hv' => ?_
    let D := sliceConditions hρ v K.c
    have : Finite D.Cond := inferInstanceAs (Finite (ULift _))
    have := Fintype.ofFinite (ULift.{u} (InputSet ρ))
    exact ⟨D.families K.isComatrix ⋙ CategoryTheory.uliftFunctor.{u + 1},
      D.familiesPoints K.isComatrix, fun y => ULift.up (cutFamily hρ K.c K.isComatrix y),
      D.isIndProjectiveOnAlgebras_familiesPoints K.isComatrix K.adjoin_eq_top K.isIntegral,
      fun φ => congrArg ULift.up (cutFamily_push hρ K.c K.isComatrix φ),
      fun he _ h => (existsUnique_sliceHom_of_cutFamily (hC := hC) (hC' := hC') hρ K.c K.isComatrix
        K.adjoin_eq_top he (congrArg ULift.down h)).exists⟩
  · refine fun _ _ m _ _ => ⟨∅, fun z g _ => ⟨fun _ => by simp, fun _ => ?_⟩⟩
    obtain ⟨⟨a, γ⟩, hγ, h⟩ := exists_initial_slice_of_not_isHecke hC hC' hρ _
    obtain ⟨⟨l, hl⟩⟩ := (h ⟨_, 𝟙 _⟩).1
    obtain ⟨⟨f, hf⟩⟩ := (h ⟨z, m ≫ _⟩).1
    exact exists_map_eq_of_initial hγ hl hf

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **A map of chains is determined by that of their outer parts.** -/
theorem chainTransport_map_injective {a b : (operationFibre (chainBase k H X) hC hC' ρ).obj} :
    Function.Injective ((operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)).map :
      (a ⟶ b) → _) := fun l l' h => by
  have nat (l : a ⟶ b) : l.1 ≫ transportHom (chainBase k H X) hC (toOutputPart ρ) b = _ :=
    (transportTransformation (chainBase k H X) hC hC' (toOutputPart ρ)).naturality l
  have e := (nat l).trans ((congrArg (_ ≫ ·) (congrArg Subtype.val h)).trans (nat l').symm)
  have hb := map_transportHom (chainBase k H X) hC (toOutputPart ρ) b
  have hs := transportObj_snd (chainBase k H X) hC (toOutputPart ρ) b
  have hi : IsIso (ChainPoint.Hom.map (transportHom (chainBase k H X) hC (toOutputPart ρ) b)) := by
    rw [show ChainPoint.Hom.map _ = eqToHom hs from congrArg Prod.snd hb]
    exact (eqToIso hs).isIso_hom
  obtain ⟨hl, hk⟩ := surjective_labelMap_of_eq b.2 (transportObj _ _ _ b).2.symm
    (congrArg Prod.fst hb)
  exact Subtype.ext (eq_of_comp_part hl hk
    ((chainFibre_hom_operation l).trans (chainFibre_hom_operation l').symm)
    ((cancel_mono (ChainPoint.Hom.map (transportHom (chainBase k H X) hC (toOutputPart ρ) b))).1
      (congrArg ChainPoint.Hom.map e)) e)

end MainEquivalence
