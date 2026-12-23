import Canon.Lemmas.DerivedGeometry.DGModule.PerfectTransport
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TwistPerfect
import Canon.Lemmas.LanglandsSpectral.TORI.DualisableAlong
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConservativeInverse
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedPoints

/-!
# Invertible crystals on prestacks that reach points smooth locally

Let a morphism of prestacks in groupoids reach every point of the target over a reduced algebra
smooth locally.  A crystal on the target whose pullback is invertible has perfect values at the
points that are reached, so it is dualisable by descent; and its evaluation and coevaluation are
isomorphisms, since the pullback is conservative.

## Main results

* `SatakeTheory.isPerfect_evaluation_of_edge`: perfect values spread along edges of dg points.
* `SatakeTheory.isUnit_of_reached`: units are detected on the source.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory MonoidalCategory SSet InfinityCat
open InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
open DerivedGeometry.ClassicalPrestack (deRham deRhamMap)

noncomputable section

namespace SatakeTheory

/-- The edges of the family of sections at a parameter are constant in the parameters. -/
theorem snd_sectionFamily_σ {X K A T : SSet.{u}} (q : X ⟶ A ⊗ T) (f : K ⟶ A) (t : T _⦋0⦌)
    (e : K _⦋1⦌) (z : (MarkedPair.sectionsAt q (f ▷ T) t : SSet.{u}) _⦋0⦌) :
    (q.app _ ((MarkedPair.sectionFamily q (f ▷ T) t).app _
      (e, (MarkedPair.sectionsAt q (f ▷ T) t : SSet.{u}).σ 0 z))).2 = T.σ 0 t := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (MarkedPair.sectionFamily_comp (q := q) (g := f ▷ T) (t := t) =≫ snd _ _) (op ⦋1⦌))
    ((e, (MarkedPair.sectionsAt q (f ▷ T) t : SSet.{u}).σ 0 z) :
      (K ⊗ MarkedPair.sectionsAt q (f ▷ T) t : SSet.{u}) _⦋1⦌)
  exact h.trans (SSet.const_app_one_eq_σ _ _)

section Edge

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- **A sheaf with perfect value at a dg point has perfect values where its edges lead.** -/
theorem isPerfect_evaluation_of_edge (e : Edge y y')
    (h : ∀ a, ((tupleOf ((evaluation Y y ≫ (DerivedGeometry.Mod _).ι).app _ x.1)).obj
      a).toDGModule.IsPerfect) :
    ∀ a, ((tupleOf ((evaluation Y y' ≫ (DerivedGeometry.Mod _).ι).app _ x.1)).obj
      a).toDGModule.IsPerfect := by
  let g := dgPoints.algebra Y ▷ NFin.{u + 1}
  let S := MarkedPair.sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)
  let s := MarkedPair.sectionFamily (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)
  let z : S _⦋0⦌ := x
  have hval : ∀ v, (evaluation Y v ≫ (DerivedGeometry.Mod _).ι).app _ x.1 = s.app _ (v, z) :=
    fun v => ((sectionFamily_app_eq_eval _ g _ v z).trans (congrArg
      (fun f : (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k => f.app _ x.1)
        (show evaluation Y v ≫ (DerivedGeometry.Mod _).ι = coCartesianSectionsEval
          (moduleFamilyProj k) g v from Subcomplex.lift_ι _ _).symm)).symm
  have hδ : ∀ i : Fin 2, (moduleFamily k).δ i
      (s.app (op ⦋1⦌) (e.edge, (S : SSet.{u + 1}).σ 0 z)) =
        s.app _ ((dgPoints Y : SSet.{u + 1}).δ i e.edge, z) :=
    fun i => (SSet.δ_naturality_apply s i _).symm.trans (congrArg (s.app _) (Prod.ext rfl (by
      fin_cases i
      · exact (S : SSet.{u + 1}).δ_comp_σ_self_apply (i := (0 : Fin 1)) z
      · exact (S : SSet.{u + 1}).δ_comp_σ_succ_apply (i := (0 : Fin 1)) z)))
  have h₀ := hδ 0
  have h₁ := hδ 1
  rw [e.tgt_eq] at h₀
  rw [e.src_eq] at h₁
  rw [hval, ← h₁] at h
  rw [hval, ← h₀]
  exact isPerfect_δ_zero_of_isCoCartesianEdge (MarkedPair.isCoCartesianEdge_sectionFamily e.edge z)
    (snd_sectionFamily_σ _ _ _ _ _) h

end Edge

variable {k : Type u} [Field k] [CharZero k]

section Pullback

variable {Y Y' : Prestack k} (f : Y ⟶ Y') {x : (QCoh Y' : SSet.{u + 1}) _⦋0⦌}

/-- A sheaf with perfect pullback has perfect values at the images of dg points. -/
theorem isPerfect_evaluation_dgPointsMap
    (hx : IsPerfectObject Y ((underlyingPullback f).app _ x))
    (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∀ a, ((tupleOf ((evaluation Y' ((dgPointsMap f).app _ z) ≫
      (DerivedGeometry.Mod _).ι).app _ x.1)).obj a).toDGModule.IsPerfect := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback_evaluation_ι f z) (op ⦋0⦌)) x.1
  rw [NatTrans.comp_app_apply] at h
  rw [← h]
  exact hx z

/-- A dualisable sheaf is invertible if a conservative pullback of it is so. -/
theorem isUnit_of_isConservative (hf : IsConservative (underlyingPullback f))
    (hd : IsDualisable (qcohProj Y') x) (hx : IsUnit (pullbackClass f (sheafClass x))) :
    IsUnit (sheafClass x) := by
  have := quasicategory_dgAlgebra k
  have hY := quasicategory_qcoh Y
  have hY' := quasicategory_qcoh Y'
  have hF := isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f
  rw [pullbackClass_sheafClass] at hx
  obtain ⟨B, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 hx
  exact (isUnit_toSkeleton_iff _).2 (@exists_tensorIso_of_isConservative
    (qcohTensorCategory Y' (isSymmetricMonoidal_qcoh Y'))
    (qcohTensorCategory Y (isSymmetricMonoidal_qcoh Y)) _ hF hY' hY hf x hd B e₁ e₂)

end Pullback

/-- Invertible sheaves are dualisable. -/
theorem isDualisable_of_isUnit {Y : Prestack k} {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : IsUnit (sheafClass x)) : IsDualisable (qcohProj Y) x :=
  let ⟨B, p, _⟩ := (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 hx)
  (isDualisable_iff_exactPairing
    (C := qcohTensorCategory Y (isSymmetricMonoidal_qcoh Y))).2 ⟨B, ⟨p⟩⟩

variable {X Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- A crystal with perfect pullback has perfect values at the dg points that are reached. -/
theorem isPerfect_evaluation_of_reached {x : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsPerfectObject Z.deRham ((underlyingPullback (deRhamMap G)).app _ x))
    {v : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : v ∈ X.reachedPoints fun z : Z.obj => G.obj z) :
    ∀ a, ((tupleOf ((evaluation X.deRham v ≫ (DerivedGeometry.Mod _).ι).app _ x.1)).obj
      a).toDGModule.IsPerfect :=
  let ⟨_, ⟨g⟩⟩ := hv
  let ⟨z, ⟨e⟩⟩ := ClassicalPrestack.exists_edge_dgPointsMap G v g
  isPerfect_evaluation_of_edge e (isPerfect_evaluation_dgPointsMap (deRhamMap G) hx z)

/-- **A class is a unit if it is so on a prestack that reaches the points smooth locally.** -/
theorem isUnit_of_reached
    (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (y : X.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {c : SheafClasses (deRham X)} (hc : IsUnit (pullbackClass (deRhamMap G) c)) : IsUnit c := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints X.deRham
  have hG' : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (z : Z.obj) (y : X.obj) (m : x ⟶ y), Nonempty (G.obj z ⟶ y) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := fun x hx p =>
    let ⟨y, m, ⟨z, hz⟩, h⟩ := hG x hx p
    ⟨z, y, m, hz, h⟩
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  have hx := hc
  rw [pullbackClass_sheafClass] at hx
  have hp := isPerfectObject_of_isDualisable Z.deRham (isDualisable_of_isUnit hx)
  have hd := X.descends_reachedPoints (fun z : Z.obj => G.obj z) hG'
  exact isUnit_of_isConservative (deRhamMap G)
    (ClassicalPrestack.isConservative_dmodPullback_of_reached G hG')
    (LanglandsSpectral.isDualisable_of_descends_along (fun _ _ h => h.isDualisable) X.deRham _ hd
      fun w => isPerfect_evaluation_of_reached G hp ((vertex_mem_fullSubcomplex_iff w.1).1 w.2)) hc

end SatakeTheory

end
