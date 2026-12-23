import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LevelPush
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypeCrystals

/-!
# Lattices moved by families of loops

A family of loops moves the lattices of a level to those of a higher level, by a map of schemes.  So
a crystal on the lattices of loops `h` with parameters that vanishes where `g⁻¹ h` does not lie in
the closure of an orbit vanishes on an open set, and off it the `h⁻¹ g` lie in the closure of the
opposite orbit.

## Main definitions

* `SatakeTheory.HeckeSlices.moveLattices`: the map of schemes.

## Main results

* `SatakeTheory.HeckeSlices.lift_moveLattices`: the lattices of loops.
* `SatakeTheory.HeckeSlices.exists_classWindow_eq_of_field`: lattices over fields.
* `SatakeTheory.HeckeSlices.exists_isZero_openPull`: the support of a crystal.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open SatakeTheory.OneLabel hiding Crystals
open LanglandsSatake (graphAct)
open SatakeTheory.OpenWindow SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

section Moves

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N N' M : ℕ} {C S : CommAlgCat.{u} k} {γ : LoopGroup k H C}

/-- Loops of a level have inverses of this level. -/
theorem hasLevel_inv (hγ : OneLabel.HasLevel ρ N γ) : OneLabel.HasLevel ρ N γ⁻¹ :=
  ⟨hγ.2, (inv_inv γ).symm ▸ hγ.1⟩

/-- **The lattices moved by a family of loops.** -/
def moveLattices (hγ : OneLabel.HasLevel ρ N' γ) (hM : N + N' ≤ M) :
    testScheme C ⨯ ρ.latticeAmbient N k ⟶ ρ.latticeAmbient M k :=
  prod.map (graphPointOver hγ hM) (𝟙 _) ≫ graphAct ρ N M

variable [Algebra.FinitePresentation k H]

/-- The lattice of a class is that of its loops. -/
theorem classWindow_eq_loopPointOver {h : LoopGroup k H S} (hh : OneLabel.HasLevel ρ N h)
    (hN : IsLoopClass ρ N (loopTorsorClass k H S h)) : classWindow hN = loopPointOver hh :=
  Over.OverMorphism.ext (classWindow_left hN hh rfl)

/-- **A family of loops moves the lattice of a loop** to that of the product. -/
theorem lift_moveLattices (hγ : OneLabel.HasLevel ρ N' γ) (hM : N + N' ≤ M) (r : C ⟶ S)
    {h : LoopGroup k H S} (hN : IsLoopClass ρ N (loopTorsorClass k H S h))
    (hγh : IsLoopClass ρ M (loopTorsorClass k H S
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom r.hom) γ * h))) :
    prod.lift (testHom r) (classWindow hN) ≫ moveLattices hγ hM = classWindow hγh := by
  rw [moveLattices, prod.lift_map_assoc, Category.comp_id, graphPointOver_pointsMap,
    classWindow_eq_loopPointOver (isLoopClass_loopTorsorClass.1 hN),
    classWindow_eq_loopPointOver (isLoopClass_loopTorsorClass.1 hγh), graphPointOver_graphAct]

end Moves

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H} {N : ℕ}

include hH T

/-- **Limits of lattices of loops over a field** are lattices of loops. -/
theorem exists_classWindow_eq_of_field {K : Type u} [Field K] [Algebra k K]
    (y : testScheme (.of k K) ⟶ ρ.latticeAmbient N k)
    (hy : Set.range y.left ⊆ closure (ρ.levelPoints N Set.univ)) :
    ∃ (h : LoopGroup k H (CommAlgCat.of k K)) (hN : IsLoopClass ρ N (loopTorsorClass k H _ h)),
      classWindow hN = y := by
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_point (R := K) hH T (Over.w y) hy ⊥
  have hf' : IsUnit f := isUnit_iff_ne_zero.2 fun h => hf (h ▸ zero_mem _)
  let i : CommAlgCat.of k K ⟶ .of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k K _)
  let r : CommAlgCat.of k (Localization.Away f) ⟶ .of k K :=
    CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom (f := AlgHom.id k K) f hf')
  have hr : i ≫ r = 𝟙 _ :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => IsLocalization.Away.lift_eq f hf' a)
  have hN : IsLoopClass ρ N (loopTorsorClass k H (.of k (Localization.Away f)) g) := ⟨g, hg, rfl⟩
  have hy' : classWindow hN = testHom i ≫ y :=
    Over.OverMorphism.ext ((classWindow_left hN hg rfl).trans e)
  refine ⟨_, ⟨_, hg.map r.hom, rfl⟩, ?_⟩
  calc _ = testHom r ≫ classWindow hN := ((map_classWindow hN r).trans
        ((classWindow_eq_iff _ _).2 (map_loopTorsorClass r g))).symm
    _ = y := by
      rw [hy', ← Category.assoc, ← testHom_comp, hr]
      exact (congrArg (· ≫ y) ((algSpec (.of k)).map_id _)).trans (Category.id_comp y)

variable {X : Over (Spec (CommRingCat.of k))} {b : BunPoint X (hopfGroup k H)}
  (hb : Algebra.Smooth k b.algebra) {g : LoopGroup k H b.algebra} {N' M : ℕ}
  (hg : OneLabel.HasLevel ρ N' g) (hM : N + N' ≤ M) {l : Λ →+ ℤ}
  (hl : ρ.IsBounded M (T.loopPoint l)) {P : Transforms.Crystals (schemePoints (sliceAmbient b ρ N))}

include hb hg hM hl

attribute [local instance] zariskiTopologyPoints

/-- **The support of a crystal on lattices** that vanishes where a family of loops does not move the
lattice to the closure of an orbit. -/
theorem exists_isZero_openPull
    (hP : ZeroOver {a : (schemePoints (sliceAmbient b ρ N)).obj |
      Set.range a.2.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)}
        ((Crystals.toStable _).obj P))
    (hZ : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (r : b.algebra ⟶ .of k K)
      (h : LoopGroup k H (CommAlgCat.of k K)) (hN : IsLoopClass ρ N (loopTorsorClass k H _ h))
      (hM : OneLabel.HasLevel ρ M ((pointsMap k H (LaurentSeries.mapCoeffAlgHom r.hom) g)⁻¹ * h)),
        ¬ Set.range (windowPoint hM) ⊆ ρ.schubertVariety T M (-l) →
          IsZero ((Crystals.pull (schemeMap (prod.lift (testHom r) (classWindow hN)))).obj P)) :
    ∃ O : (sliceAmbient b ρ N).left.Opens, IsZero ((openPull O).obj P) ∧
      ∀ (r : b.algebra ⟶ .of k k) (y : testScheme (.of k k) ⟶ ρ.latticeAmbient N k),
        ¬ Set.range (prod.lift (testHom r) y).left ⊆ O →
          ∃ (h : LoopGroup k H k) (hN : IsLoopClass ρ N (loopTorsorClass k H (.of k k) h)),
            classWindow hN = y ∧ loopQuotientPoint k H (.of k k)
              (h⁻¹ * pointsMap k H (LaurentSeries.mapCoeffAlgHom r.hom) g) ∈
                closure (T.arcOrbit l) := by
  let f : sliceAmbient b ρ N ⟶ ρ.latticeAmbient M k :=
    moveLattices (hasLevel_inv hg) hM
  let Z : (sliceAmbient b ρ N).left.Opens :=
    f.left ⁻¹ᵁ ⟨(ρ.schubertVariety T M (-l))ᶜ, isClosed_closure.isOpen_compl⟩
  let O := Z ⊔ sliceCompl b ρ N
  have hlev {C : CommAlgCat.{u} k} (r : b.algebra ⟶ C) {h : LoopGroup k H C}
      (hN : IsLoopClass ρ N (loopTorsorClass k H C h)) : OneLabel.HasLevel ρ M
        ((pointsMap k H (LaurentSeries.mapCoeffAlgHom r.hom) g)⁻¹ * h) :=
    ((hasLevel_inv (hg.map r.hom)).mul (isLoopClass_loopTorsorClass.1 hN)).mono hM
  have key {C : CommAlgCat.{u} k} (r : b.algebra ⟶ C) {h : LoopGroup k H C}
      (hN : IsLoopClass ρ N (loopTorsorClass k H C h)) (p) :
      f.left ((prod.lift (testHom r) (classWindow hN)).left p) = windowPoint (hlev r hN) p := by
    have e := lift_moveLattices (hasLevel_inv hg) hM r hN
      (isLoopClass_loopTorsorClass.2 ((map_inv (pointsMap k H
        (LaurentSeries.mapCoeffAlgHom r.hom)) g).symm ▸ hlev r hN))
    exact (congrArg (fun m => m.left p) e).trans (congrArg (fun m => m p) (classWindow_left _
      (hlev r hN) (congrArg (fun γ => loopTorsorClass k H C (γ * h)) (map_inv _ g).symm)))
  have : LocallyOfFiniteType (openPart O).hom := by
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k b.algebra))) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 hb)
    have h' : smoothSeparatedFiniteType k (sliceAmbient b ρ N) := smoothSeparatedFiniteType_prod
      ⟨h, inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
      (smoothSeparatedFiniteType_latticeAmbient ρ N)
    have := h'.1
    exact inferInstanceAs (LocallyOfFiniteType (O.ι ≫ (sliceAmbient b ρ N).hom))
  refine ⟨O, isZero_of_forall_field fun K _ _ y => ⟨AlgebraicClosure K, inferInstance,
    inferInstance, IsScalarTower.toAlgHom k K (AlgebraicClosure K), ?_⟩, fun r y hy => ?_⟩
  · let v : testScheme (.of k (AlgebraicClosure K)) ⟶ openPart O :=
      testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K))) ≫ y
    suffices h : IsZero ((Crystals.pull (schemeMap (v ≫ openPartι O))).obj P) by
      rw [← schemeMap_comp, Crystals.pull_comp] at h
      exact h
    let w := v ≫ openPartι O
    have hw (p) : w.left p ∈ O := (v.left p).property
    by_cases hw' : Set.range w.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)
    · refine Crystals.isZero_pull_iff.2 fun y hy => hP y ?_
      obtain ⟨a, ha⟩ := hy
      rw [← ha]
      rintro _ ⟨p, rfl⟩
      exact hw' ⟨a.2.left p, rfl⟩
    · obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Set.not_subset.1 hw'
      have hpt (q) : q = p := Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) _ _
      obtain ⟨h, hN, e⟩ := exists_classWindow_eq_of_field hH T (w ≫ prod.snd) (by
        rintro _ ⟨q, rfl⟩
        rw [hpt q]
        exact not_not.1 hp)
      let r : b.algebra ⟶ .of k (AlgebraicClosure K) :=
        (algSpec.fullyFaithful.preimage (w ≫ prod.fst)).unop
      have hr : testHom r = w ≫ prod.fst := algSpec.fullyFaithful.map_preimage (w ≫ prod.fst)
      have hw'' : prod.lift (testHom r) (classWindow hN) = w := by
        rw [hr, e]
        exact prod.hom_ext (prod.lift_fst _ _) (prod.lift_snd _ _)
      change IsZero ((Crystals.pull (schemeMap w)).obj P)
      rw [← hw'']
      refine hZ _ r h hN (hlev r hN) fun hz => ((hw p).resolve_right hp) ?_
      have hk := key r hN p
      rw [hw''] at hk
      exact hk ▸ hz ⟨p, rfl⟩
  · obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Set.not_subset.1 hy
    have hpt (q) : q = p := Subsingleton.elim (α := PrimeSpectrum k) _ _
    obtain ⟨hp, hp'⟩ := not_or.1 hp
    obtain ⟨h, hN, rfl⟩ := exists_classWindow_eq_of_field hH T y (by
      rintro _ ⟨q, rfl⟩
      rw [hpt q]
      exact congrArg (fun m => m.left p) (prod.lift_snd (testHom r) y) ▸ not_not.1 hp')
    refine ⟨h, hN, rfl, ?_⟩
    have hz : windowPoint (hlev r hN) p ∈ ρ.schubertVariety T M (-l) :=
      key r hN p ▸ not_not.1 hp
    have hi := hlev r hN
    have hi' := hasLevel_inv hi
    have h₁ := (range_windowPoint_inv_subset_variety T hi hi' hH hl).2 (by
      rintro _ ⟨q, rfl⟩
      exact hpt q ▸ hz)
    have e : h⁻¹ * pointsMap k H (LaurentSeries.mapCoeffAlgHom r.hom) g =
        ((pointsMap k H (LaurentSeries.mapCoeffAlgHom r.hom) g)⁻¹ * h)⁻¹ := by
      rw [mul_inv_rev, inv_inv]
    rw [e, ← ρ.loopClosedPoint_mem_levelPoints hH T hi'.isBounded,
      ← ρ.closure_levelPoints_inter_closedPoints_eq hH T isClosed_closure]
    refine ⟨ρ.schubertVariety_subset_closure_levelPoints T l ?_, ρ.isClosed_loopClosedPoint _⟩
    have h₂ := h₁ ⟨IsLocalRing.closedPoint k, rfl⟩
    rwa [windowPoint_eq_loopPoint_of_field] at h₂

end SatakeTheory.HeckeSlices

end
