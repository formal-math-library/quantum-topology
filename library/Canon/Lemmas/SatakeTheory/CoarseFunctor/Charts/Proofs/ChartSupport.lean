import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal

/-!
# Crystals on charts that are supported on closed subsets

A crystal on a chart is supported on the zeros of an ideal if every element of its cohomology
modules is killed by a power of the ideal. Such a crystal is zero along the maps of points that
avoid the zeros, as functions of the ideal are invertible smooth locally there.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_of_forall_hoPull`: crystals that are zero smooth locally.
* `SatakeTheory.CoarseFunctor.Joint.isZero_toChart_iff`: crystals that are zero on a chart.
* `SatakeTheory.CoarseFunctor.Joint.isZero_chartPull_of_map_eq_top`: crystals with support.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat Limits Opposite
  Simplicial
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SmoothCrystals (inverseImage)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] SmoothCrystals.functionsModule

open scoped TensorProduct in
/-- The inverse image of a module is zero where a function that acts locally nilpotently on it is
invertible. -/
theorem isZero_inverseImage_of_isUnit {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    {Q : ModuleCat.{u} (differentialOperators k A)} {f : A}
    (hf : ∀ q : Q, ∃ r : ℕ, (mulOperator (f ^ r) : differentialOperators k A) • q = 0)
    (hu : IsUnit (algebraMap A B f)) : IsZero ((inverseImage k A B).obj Q) := by
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ?_
  refine (subsingleton_iff_forall_eq (0 : B ⊗[A] Q)).2 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul s q =>
    obtain ⟨r, hr⟩ := hf q
    obtain ⟨v, hv⟩ := hu.pow r
    have h : s = f ^ r • (s * ↑v⁻¹) := by
      rw [Algebra.smul_def, map_pow, ← hv, mul_left_comm, Units.mul_inv, mul_one]
    rw [h, TensorProduct.smul_tmul]
    exact (congrArg (_ ⊗ₜ[A] ·) hr).trans (TensorProduct.tmul_zero _ _)

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **A crystal is zero** if its pullbacks along morphisms that reach every point smooth locally
are. -/
theorem isZero_of_forall_hoPull {ι : Type (u + 1)} {Z : ι → ClassicalPrestack k}
    (G : ∀ i, (Z i).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : ι) (z : (Z i).obj) (b : X.obj) (m : x ⟶ b), Nonempty ((G i).obj z ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {K : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hK : ∀ i, IsZero ((hoPull (deRhamMap (G i))).obj K)) : IsZero K := by
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (QCoh X.deRham : SSet.{u + 1}))
    (x := K.as.as) (y := K.as.as) (0 : K ⟶ K)
  have h : IsIso (0 : K ⟶ K) := he ▸ (isInvertibleEdge_iff_isIso_class e).1
    (LanglandsSpectral.isInvertibleEdge_of_forall_dmodPullback G hG e fun i =>
      (isInvertibleEdge_iff_isIso_class _).2 ⟨𝟙 _, (hK i).eq_of_src _ _, (hK i).eq_of_src _ _⟩)
  exact IsZero.of_epi_eq_zero (0 : K ⟶ K) rfl

/-- A crystal is zero on the chart of a point exactly when it is on the scheme. -/
theorem isZero_toChart_iff {x : X.obj} {N : StableHomotopy (isStableCategory_qcoh X.deRham)} :
    IsZero ((toChart x).obj N) ↔ IsZero ((chartRestriction x).obj N) := by
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op x))).deRham)
    (areNaturallyEquivalent_chartToScheme X x)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  obtain ⟨i⟩ := h
  exact ⟨fun h => IsZero.of_full_of_faithful_of_isZero (ofScheme x) _ (h.of_iso (i.app N)),
    fun h => (Functor.map_isZero (ofScheme x) h).of_iso (i.app N).symm⟩

/-- A crystal on a chart is zero along a map of points if it is so smooth locally on the target. -/
theorem isZero_chartPull_of_forall {b c : X.obj} (n : b ⟶ c) {W : ChartCrystal b}
    (h : ∀ {y : X.obj} (s : c ⟶ y) (p : PrimeSpectrum (X.p.obj y)), ∃ (y' : X.obj) (l : y ⟶ y'),
      (X.p.map l).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map l).hom.toRingHom) ∧
          IsZero ((chartPull (n ≫ s ≫ l)).obj W)) : IsZero ((chartPull n).obj W) := by
  refine isZero_of_forall_hoPull
    (ι := {v : (coyoneda.obj (op c)).Elements // IsZero ((chartPull (n ≫ v.2)).obj W)})
    (fun v => chartMap v.1.2) (fun v _ p => ?_) fun v => ?_
  · obtain ⟨y', l, hl, hp, hz⟩ := h v.2 p
    exact ⟨⟨⟨y', v.2 ≫ l⟩, hz⟩, ⟨y', 𝟙 y'⟩, ⟨y', v.2 ≫ l⟩, ⟨l, rfl⟩, ⟨⟨𝟙 y',
      (Category.comp_id _).trans (Category.comp_id _)⟩⟩, hl, hp⟩
  · exact (Functor.congr_obj (chartPull_chartPull n v.1.2) W).symm ▸ v.2

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- A crystal on a chart is zero where a function that acts locally nilpotently on its cohomology is
invertible. -/
theorem isZero_chartPull_of_isUnit {b y : X.obj} [Algebra.Smooth k (X.p.obj b)] {W : ChartCrystal b}
    {f : X.p.obj b} (hf : ∀ (n : ℤ) (q : (DerivedCategory.homologyFunctor
      (ModuleCat.{u} (differentialOperators k (X.p.obj b))) n).obj ((chartOperators b).obj W)),
        ∃ r : ℕ, (mulOperator (f ^ r) : differentialOperators k (X.p.obj b)) • q = 0)
    {g : b ⟶ y} (hg : IsUnit ((X.p.map g).hom f)) : IsZero ((chartPull g).obj W) := by
  let L := CommAlgCat.of k (Localization.Away f)
  let a : X.p.obj b ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj b) _)
  obtain ⟨b', l, e, hl⟩ := X.exists_lift_iso b a
  have hls : (X.p.map l).hom.toRingHom.Smooth := by
    rw [hl]
    exact (RingHom.Smooth.holdsForLocalizationAway _ f).comp
      (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  let χ₀ : L ⟶ X.p.obj y := CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers f)
    (f := (X.p.map g).hom) fun ⟨_, n, hn⟩ => hn ▸ (map_pow (X.p.map g).hom f n).symm ▸ hg.pow n)
  have hχ₀ : X.p.map g = a ≫ χ₀ := CommAlgCat.hom_ext (AlgHom.ext fun c =>
    (IsLocalization.lift_eq (M := Submonoid.powers f) _ c).symm)
  obtain ⟨χ, -, hχ⟩ := X.exists_factor l g (e.inv ≫ χ₀) (by
    rw [hl, Category.assoc, e.hom_inv_id_assoc, hχ₀])
  have : Algebra.Smooth k (X.p.obj b') := smooth_of_smooth_map hls
  rw [← hχ, ← chartPull_chartPull]
  refine Functor.map_isZero (chartPull χ)
    (IsZero.of_full_of_faithful_of_isZero (chartOperators b') _ ?_)
  obtain ⟨i⟩ := nonempty_chartPull_iso l
  refine IsZero.of_iso ?_ (i.app W).symm
  let := (X.p.map l).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj b) (X.p.obj b') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map l).hom.commutes c).symm
  have : Algebra.Smooth (X.p.obj b) (X.p.obj b') := hls
  have : Module.Flat (X.p.obj b) (X.p.obj b') := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := X.p.obj b) (S := X.p.obj b')
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback (X.p.map l).hom)
  refine DerivedCategory.isZero_of_homology fun n => ?_
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k (X.p.obj b'))) n
  have hu : IsUnit ((X.p.map l).hom f) := by
    rw [hl]
    exact (IsLocalization.Away.algebraMap_isUnit f).map e.hom.hom
  exact (isZero_inverseImage_of_isUnit (hf n) hu).of_iso (H.mapIso (d.app _) ≪≫
    ((inverseImage k (X.p.obj b) (X.p.obj b')).mapDerivedHomologyIso n).app _)

/-- **A crystal on a chart that is supported on the zeros of an ideal** is zero along the maps of
points that avoid them. -/
theorem isZero_chartPull_of_map_eq_top {b c : X.obj} [Algebra.Smooth k (X.p.obj b)]
    {W : ChartCrystal b} {I : Ideal (X.p.obj b)}
    (hI : ∀ (n : ℤ) (q : (DerivedCategory.homologyFunctor
      (ModuleCat.{u} (differentialOperators k (X.p.obj b))) n).obj ((chartOperators b).obj W)),
        ∃ r : ℕ, ∀ f ∈ I ^ r, (mulOperator f : differentialOperators k (X.p.obj b)) • q = 0)
    {n : b ⟶ c} (h : I.map (X.p.map n).hom = ⊤) : IsZero ((chartPull n).obj W) := by
  refine isZero_chartPull_of_forall n fun {y} s p => ?_
  obtain ⟨f, hf, hp⟩ : ∃ f ∈ I, (X.p.map (n ≫ s)).hom f ∉ p.asIdeal := by
    by_contra! h'
    have h₁ : I.map (X.p.map n).hom ≤ p.asIdeal.comap (X.p.map s).hom :=
      Ideal.map_le_iff_le_comap.2 fun f hf => by
        have := h' f hf
        rwa [Functor.map_comp] at this
    exact p.2.ne_top (Ideal.comap_eq_top_iff.1 (top_le_iff.1 (h ▸ h₁)))
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap (X.p.obj y)
      (Localization.Away ((X.p.map (n ≫ s)).hom f)))) := by
    rwa [PrimeSpectrum.localization_away_comap_range _ ((X.p.map (n ≫ s)).hom f)]
  obtain ⟨y', l, e, hl, hs, hq⟩ := OneLabel.exists_smooth_map y (S := CommAlgCat.of k
    (Localization.Away ((X.p.map (n ≫ s)).hom f))) (CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _))
      (RingHom.Smooth.holdsForLocalizationAway _ ((X.p.map (n ≫ s)).hom f)) q
  refine ⟨y', l, hs, hq, isZero_chartPull_of_isUnit (f := f) (fun i q => ?_) ?_⟩
  · obtain ⟨r, hr⟩ := hI i q
    exact ⟨r, hr _ (Ideal.pow_mem_pow hf r)⟩
  · rw [← Category.assoc, Functor.map_comp, hl]
    exact (IsLocalization.Away.algebraMap_isUnit ((X.p.map (n ≫ s)).hom f)).map (eqToHom e).hom

end SatakeTheory.CoarseFunctor.Joint
