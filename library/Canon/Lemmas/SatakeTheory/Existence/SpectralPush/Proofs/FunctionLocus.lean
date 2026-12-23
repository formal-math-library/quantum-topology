import Canon.Lemmas.DerivedGeometry.FlatDescent.LocalisationFlat
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.CoverDetection
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentDecomposition
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedInduction

/-!
# Sets of points cut out by functions

A set of vertices of a left fibration over semifree algebras is cut out when near each vertex it is
the common zero locus of finitely many functions on `H₀`: outside it the modules are detected on
the localisations at these functions.

## Main definitions and results

* `SatakeTheory.hasLocalisations_dgAlgebraPiZero`: semifree algebras have localisations.
* `SatakeTheory.isZero_hoObj_of_localisations`: localisations detect zero modules.
* `SatakeTheory.IsFunctionLocus`: common zero loci.
* `SatakeTheory.IsFunctionLocus.isLocallyCutOut`: they are cut out.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair DerivedGeometry

noncomputable section

namespace SatakeTheory

variable {k : Type u}

/-- The localisation of a semifree algebra inverts the class of a cycle universally. -/
theorem isLocalisationAt_incl [CommRing k] [Algebra ℚ k] (R : (semifreeAlgebras k).Obj)
    (a : R.1.zeroCycles) :
    IsLocalisationAt (dgAlgebraPiZero k)
      (algebraEdge (R := R) (S := Localisation.obj R a) (Localisation.incl a))
      (pointRingEquiv R (CommDGAlgCat.zeroCycleClass R.1 a)) := by
  rw [pointRingEquiv_zeroCycleClass]
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨hunit, huniv⟩ := Localisation.existsUnique_of_isUnit R a
    (E := Localisation.obj R a) (Localisation.incl a) (Localisation.isLocalization_zeroMap a G)
  exact ⟨Localisation.isCoCartesianEdge_incl R a, hunit, huniv⟩

/-- **Semifree algebras have localisations** at the elements of `H₀`. -/
theorem hasLocalisations_dgAlgebraPiZero [CommRing k] [Algebra ℚ k] :
    HasLocalisations (dgAlgebraPiZero k) := by
  intro s r
  obtain ⟨R, rfl⟩ : ∃ R : (semifreeAlgebras k).Obj, algebraVertex R = s :=
    exists_algebraVertex_eq s
  obtain ⟨x, rfl⟩ := (pointRingEquiv R).surjective r
  obtain ⟨a, rfl⟩ := CommDGAlgCat.zeroCycleClass_surjective x
  exact ⟨_, _, isLocalisationAt_incl R a⟩

variable [Field k] [CharZero k]

/-- **Localisations detect zero modules** when their functions generate the unit ideal. -/
theorem isZero_hoObj_of_localisations {s : (DGAlgebra k) _⦋0⦌} {n : ℕ}
    {r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) s} (hr : Ideal.span (Set.range r) = ⊤)
    (x : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ i (t : (DGAlgebra k) _⦋0⦌) (e : SSet.Edge s t),
      IsLocalisationAt (dgAlgebraPiZero k) e (r i) → ∀ F : (InfinityCat.fibre (moduleOneProj k) s :
        SSet.{u + 1}) ⟶ InfinityCat.fibre (moduleOneProj k) t,
      IsAssociatedFunctor (moduleOneProj k) e F → Limits.IsZero (SSet.hoObj (F.app _ x))) :
    Limits.IsZero (SSet.hoObj x) := by
  obtain ⟨R, rfl⟩ : ∃ R : (semifreeAlgebras k).Obj, algebraVertex R = s :=
    exists_algebraVertex_eq s
  choose a ha using fun i => CommDGAlgCat.zeroCycleClass_surjective ((pointRingEquiv R).symm (r i))
  have ha' : ∀ i, pointRingEquiv R (CommDGAlgCat.zeroCycleClass R.1 (a i)) = r i := fun i => by
    rw [ha, RingEquiv.apply_symm_apply]
  have hz : Ideal.span (Set.range fun i => CommDGAlgCat.toZeroHomology R.1 (a i)) = ⊤ := by
    have := span_range_map ((pointRingEquiv R).symm.trans
      (CommDGAlgCat.zeroClassEquiv R.1).symm : _ ≃+* R.1.zeroHomology).toRingHom hr
    convert this using 4 with i
    refine ((CommDGAlgCat.zeroClassEquiv R.1).symm_apply_eq.2 ?_).symm
    rw [CommDGAlgCat.zeroClassEquiv_toZeroHomology, ha]
    rfl
  refine isZero_hoObj_of_forall_transport (S := fun i => Localisation.obj R (a i))
    (fun i => Localisation.incl (a i)) (fun i => Localisation.isFlatMap_incl (a i)) (fun p => ?_) x
    fun i F hF => h i _ _ (ha' i ▸ isLocalisationAt_incl R (a i)) F hF
  obtain ⟨i, hi⟩ : ∃ i, CommDGAlgCat.toZeroHomology R.1 (a i) ∉ p.asIdeal := by
    by_contra! hp
    refine p.isPrime.ne_top (top_le_iff.1 (hz ▸ Ideal.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    exact hp i
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  refine ⟨i, ?_⟩
  let := (Localisation.zeroMap (a i)).toRingHom.toAlgebra
  have := Localisation.isLocalization_zeroMap (a i) G
  exact (PrimeSpectrum.localization_away_comap_range (Localisation.algebra (a i)).zeroHomology
    (CommDGAlgCat.toZeroHomology R.1 (a i))).ge hi

variable {K : SSet.{u + 1}}

/-- A set of vertices is a *function locus* if near each vertex it is where finitely many functions
fail to generate the unit ideal. -/
def IsFunctionLocus (v : K ⟶ DGAlgebra k) (Λ : Set (K _⦋0⦌)) : Prop :=
  ∀ c : K _⦋0⦌, ∃ (n : ℕ) (t : Fin n → pointRing (dgAlgebraPiZero k) v c),
    ∀ {y : K _⦋0⦌} (e : SSet.Edge c y), y ∉ Λ ↔
      Ideal.span (Set.range fun i => (pointMap (dgAlgebraPiZero k) v e).hom (t i)) = ⊤

/-- **Function loci are cut out.** -/
theorem IsFunctionLocus.isLocallyCutOut {v : K ⟶ DGAlgebra k} (hv : leftFibrations v)
    {Λ : Set (K _⦋0⦌)} (h : IsFunctionLocus v Λ) : IsLocallyCutOut (moduleFamilyProj k) v Λ := by
  intro U g hg c hc
  have := quasicategory_dgAlgebra k
  let π := dgAlgebraPiZero k
  let w := g ≫ v
  have hw : leftFibrations w := SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg hv
  obtain ⟨n, t, ht⟩ := h (g.app _ c)
  let a : ∀ y, SSet.Edge c y := fun y => (hc.nonempty_edge y).some
  let r : Fin n → ∀ y, pointRing π w y := fun i y => (pointMap π w (a y)).hom (t i)
  have hr : ∀ i, IsNaturalElement π w (r i) := fun i {y z} e => by
    obtain ⟨T⟩ := hc.nonempty_compStruct (a y) e (a z)
    have h : pointMap π w (a y) ≫ pointMap π w e = pointMap π w (a z) :=
      nerve.homEquiv_comp (T.map (w ≫ π))
    change (pointMap π w (a y) ≫ pointMap π w e).hom (t i) = (pointMap π w (a z)).hom (t i)
    rw [h]
  have hΛ : ∀ y, g.app _ y ∉ Λ ↔ Ideal.span (Set.range fun i => r i y) = ⊤ := fun y =>
    ht ((a y).map g)
  let V : Fin n → U.Subcomplex := fun i => InfinityCat.fullSubcomplex U (unitLocus π w (r i))
  refine ⟨Fin n, inferInstance, fun i => V i, fun i => (V i).ι, fun i => ⟨inferInstance,
    leftFibrations_fullSubcomplex_ι _ fun _ _ e hx =>
      IsNaturalElement.mem_unitLocus_of_edge (hr i) e hx, ?_,
      fun x => (hΛ _).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
        ((vertex_mem_fullSubcomplex_iff _).1 x.2))⟩, fun y hy m hm hmy => ?_⟩
  · obtain ⟨y, -, hy, -, hyi⟩ := exists_isStronglyInitial_inter_unitLocus (P := Set.univ)
      hasLocalisations_dgAlgebraPiZero hw (hr i) (fun _ _ => trivial) (hx := trivial)
      (hc.fullSubcomplex _)
    revert hyi
    generalize_proofs hm
    revert hm
    rw [Set.univ_inter]
    exact fun _ hyi => ⟨_, hyi⟩
  · let x : (InfinityCat.fibre (moduleOneProj k) (w.app _ y) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨m, (vertex_mem_fibre_iff _ _ _).2 hmy⟩
    refine (isFibreZero_iff_isZeroVertex x).2 ((isZero_hoObj_moduleOne_iff x).1
      (isZero_hoObj_of_localisations ((hΛ y).1 hy) x fun i t e he F hF => ?_))
    obtain ⟨e₁, h₁, h₂⟩ := hw.exists_lift_edge y e.edge e.src_eq
    obtain rfl : w.app _ (U.δ 0 e₁) = t := by rw [δ_naturality_apply w 0 e₁, h₂, e.tgt_eq]
    let E : SSet.Edge y (U.δ 0 e₁) := SSet.Edge.mk e₁ h₁ rfl
    obtain rfl : E.map w = e := SSet.Edge.ext h₂
    have hu : U.δ 0 e₁ ∈ unitLocus π w (r i) := by
      change IsUnit (r i _)
      rw [← hr i E]
      exact he.isUnit
    have hq : IsCoCartesianFibration (moduleOneProj k) :=
      (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
    exact (isZero_hoObj_moduleOne_iff _).2 ((mem_vanishingValues_iff hq x).1 hm (U.δ 0 e₁)
      ⟨i, ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hu⟩, rfl⟩ E F hF)

end SatakeTheory
