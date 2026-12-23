import Canon.Lemmas.SatakeTheory.Existence.Assembly.HalfTwist.Proofs.SpectralTwist
import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedJoins
import Canon.Lemmas.SatakeTheory.Existence.ExteriorValues
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PushedTuples
import Canon.Lemmas.SatakeTheory.Existence.Proofs.FromSpectral
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports

/-!
# Satake values from a monoidal functor

Let `S` be a monoidal functor from the representations of a connected reductive group, with
classifying stack `W`, to half-twisted crystals on the local Hecke spaces.  A map from the sheaves
on the spectral space of `W` to the crystals that keeps the operations, colimits and crystals on
tuples and takes the sheaves of the representations over one label to the values of `S` gives a map
with the values of a Satake functor, as soon as the joins of the values are perverse and the values
have the right weights.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.exists_hasSatakeValues_of_values`: the map with the values of a Satake functor.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  {S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}

/-- Composites of lifts of identities are lifts of identities. -/
theorem isHomLift_comp_ids {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] {P : 𝒳 ⥤ 𝒮} {R S : 𝒮}
    {a b c : 𝒳} {φ : a ⟶ b} {ψ : b ⟶ c} (hφ : P.IsHomLift (𝟙 R) φ) (hψ : P.IsHomLift (𝟙 S) ψ) :
    P.IsHomLift (𝟙 R) (φ ≫ ψ) := by
  obtain rfl := (IsHomLift.codomain_eq P (𝟙 R) φ).symm.trans (IsHomLift.domain_eq P (𝟙 S) ψ)
  exact IsHomLift.comp_of_lift_id P _ φ ψ

/-- **A map with the values of a Satake functor and of a monoidal functor.** -/
theorem exists_hasSatakeValues_of_values (hH : HopfAlgebra.IsReductive k H)
    (hA : HopfAlgebra.IsReductive k A) (hd : IsDualClassifyingStack P Pd η)
    (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
      IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)
    {Φ : spaceSheaves (spectralSpace X W) ⟶ localHeckeSheaves k H X}
    (hΦ : Φ ≫ sheafFamily.proj _ _ = spaceSheaves.proj (spectralSpace X W))
    (hk : ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z),
      KeepsTransports (spaceSheaves.proj (spectralSpace X W)) (sheafFamily.proj _ _) Φ f)
    (hc : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ s))
    (ht : AreNaturallyEquivalentOver (sheafFamily.proj _ _)
      ((tupleSheaves X).ι ≫ sheafFamily.pullback (spectralSpace X W).hom rfl rfl ≫ Φ)
        (automorphicPullback H X))
    (hv : ∀ V, ∃ i : S.toFunctor.obj V ≅ (mapHo Φ).obj (r.toFunctor.obj V),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom)
    (hS : ∀ V, halfTwisted k H X (S.toFunctor.obj V))
    (hperv : ∀ {n : ℕ} {U : Fin (n + 1) → FDComod.{u, u} k A} {M : (localHeckeSheaves k H X) _⦋0⦌},
      S.IsValueJoin U (joinSteps n 1) (HomotopyCategory.mk M) →
        ∀ hM, IsShiftedPerverse (n := n) M hM)
    (hsimple : ∀ {V : FDComod.{u, u} k A} {μ : Module.Dual ℤ Λ} {M}, Simple V →
      Pd.IsHighestWeight V μ → S.toFunctor.obj V = HomotopyCategory.mk M →
        ∀ hM x, IsSimpleOfWeightAt P M hM x μ.toAddMonoidHom)
    (hdelta : ∀ {V : FDComod.{u, u} k A} {M}, Module.finrank k V = 1 →
      (∀ v, V.coact v = v ⊗ₜ[k] 1) → S.toFunctor.obj V = HomotopyCategory.mk M →
        ∀ hM x, IsDeltaAtUnit P M hM x) :
    ∃ T : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      HasSatakeValues P Pd η T ∧
        ∀ {V v}, IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v →
          ∃ i : S.toFunctor.obj V ≅
              (mapHo (T ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v),
            (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
              (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
  have hη := hd.2.2.2
  have hL := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hp : IsCoCartesianFibration (spaceSheaves.proj (spectralSpace X W)) :=
    isCoCartesianFibration_spectralSheaves X W
  have := hL.1
  have := hp.1
  have := quasicategory_of_innerFibration (spaceSheaves.proj (spectralSpace X W))
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hr' (V) : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V)
      (r.toFunctor.obj V).as.as := by
    obtain ⟨O, hO, hO'⟩ := hr V
    exact (congrArg (fun x => x.as.as) hO).symm ▸ hO'
  obtain ⟨S₀, rfl, hS₀⟩ := exists_map_automorphicFamily_of_spectral hH hA hη hΦ hk hc fun V => by
    obtain ⟨i, hi⟩ := hv V
    exact ⟨_, hr' V, (isTupleClass_halfTwisted hH).image (Functor.IsStronglyCocartesian.of_isIso
      (indexFunctor (sheafFamily.proj _ _)) (𝟙 (steps 1)) i.hom) (hS V)⟩
  obtain ⟨t, ht₀, -⟩ := exists_lift_automorphicPullback (k := k) (H := H) (X := X)
  let Φ (n : ℕ) := fibreMap (S₀ ≫ (automorphicFamily k H X).ι) hΦ
    (nerveEquiv.symm (single (heckeColour.{u} n)))
  let fib {n V O} (h : IsGivenAtLabels X η n V O) : (fibre (spaceSheaves.proj (spectralSpace X W))
      (nerveEquiv.symm (single (heckeColour n))) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨O, (vertex_mem_fibre_iff _ _ _).2 h.choose⟩
  -- over one label the values are those of `S`
  obtain ⟨R, hR⟩ := exists_grassmannianFunctor (k := k) (H := H) (X := X) 0
  have key {V O} (hO : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O) hM : ∃ hM',
      Nonempty (hoObj (grassmannianRestriction (n := 0) (S₀.app _ O).1 hM) ≅
        hoObj (grassmannianRestriction (n := 0) (S.toFunctor.obj V).as.as hM')) := by
    have hM' : (S.toFunctor.obj V).as.as.1 = ComposableArrows.mk₀ (single (heckeColour 0)) :=
      nerveEquiv.injective (S.obj_toFunctor V)
    obtain ⟨i, hi⟩ := hv V
    obtain ⟨j⟩ := nonempty_iso_of_isGivenAtLabels (O := fib hO) (O' := fib (hr' V)) hη hO (hr' V)
    obtain ⟨i'⟩ := (isFibreModel_fibreHo (p := sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
        (single (heckeColour 0))).nonempty_iso
      (x := hoObj ⟨(S.toFunctor.obj V).as.as, (vertex_mem_fibre_iff _ _ _).2 hM'⟩)
      (y := hoObj ((Φ 0).app _ (fib (hr' V)))) i hi
    exact ⟨hM', ⟨(hR ((Φ 0).app _ (fib hO)) hM).some.symm ≪≫ (hoFunctor.map R).toFunctor.mapIso
      ((hoFunctor.map (Φ 0)).toFunctor.mapIso j ≪≫ i'.symm) ≪≫ (hR _ hM').some⟩⟩
  refine Exists.elim (exists_hasSatakeValues_of_spectral hd (isCoCartesianFibration_fullSubfamily hL
    (isPushforwardClosed_isHalfTwisted hH)) hS₀ ht₀ (areNaturallyEquivalentOver_fullSubfamily
      (ht₀ ▸ ht)) (fun n V O hO hM => ?_) (fun V μ O hV hμ hO hM x => ?_)
        fun V O hV hV' hO hM x => ?_) fun T ⟨ρ, hT, hρ, hρ'⟩ => ⟨T, hT, fun {V v} hV => ?_⟩
  · obtain ⟨U, x, J, m, j, hm, hj, ⟨ρ⟩⟩ := exists_retract_join (O := fib hO) hA hη hr' hO 1
    obtain ⟨R, hR⟩ := exists_grassmannianFunctor (k := k) (H := H) (X := X) n
    have hM' := (vertex_mem_fibre_iff _ _ _).1 ((Φ n).app _ J).2
    have hJ := OneLabelFunctor.IsValueJoin.map (fun _ _ f x => (hk f).keepsAt hp hΦ x) hv
      (V := U) ⟨hoObj x, j, ⟨@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ (joinSteps n 1) j
        hj.toIsHomLift, fun b => ⟨m b, (positionMap_steps b).symm ▸ hm b⟩⟩, hj⟩
    exact isShiftedPerverse_of_retract ((Retract.ofIso
      (hR ((Φ n).app _ (fib hO)) hM).some.symm).trans (((ρ.map (hoFunctor.map (Φ n)).toFunctor).map
        (hoFunctor.map R).toFunctor).trans (.ofIso (hR _ hM').some))) (hperv hJ _)
  · obtain ⟨hM', ⟨i⟩⟩ := key hO hM
    exact isSimpleOfWeightAt_of_iso i x ((vertex_mem_fullSubcomplex_iff _).1 (S₀.app _ O).2)
      (hsimple hV hμ rfl hM' x)
  · obtain ⟨hM', ⟨i⟩⟩ := key hO hM
    exact isDeltaAtUnit_of_iso i x (hdelta hV hV' rfl hM' x)
  · obtain ⟨i, hi⟩ := hv V
    obtain ⟨j⟩ := nonempty_iso_of_isGivenAtLabels (O := fib (hr' V)) (O' := fib (hρ' hV)) hη
      (hr' V) (hρ' hV)
    obtain ⟨-, w, h₀, h₁, -, he⟩ := CatTransfer.areNaturallyEquivalentOver_comp_right
      (automorphicFamily k H X).ι (r := sheafFamily.proj _ _) rfl hρ
    obtain ⟨l, -, hl⟩ := exists_iso_component h₀ h₁ (he v)
    have hj := Hecke.isHomLift_map (P := indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
        ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ))
          (isHomLift_fibreHo_map (p := spaceSheaves.proj (spectralSpace X W)) j.hom)
    exact ⟨i ≪≫ (mapHo (S₀ ≫ (automorphicFamily k H X).ι)).mapIso
      ((fibreHo (spaceSheaves.proj (spectralSpace X W)) (steps 1)).mapIso j) ≪≫ l,
        isHomLift_comp_ids hi (isHomLift_comp_ids hj hl)⟩

end SatakeTheory

end
