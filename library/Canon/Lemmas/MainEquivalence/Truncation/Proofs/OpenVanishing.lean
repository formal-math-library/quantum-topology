import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.VanishingOn
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts
import Canon.MainEquivalence.ContractingChart

/-!
# Crystals that vanish on an open part are seen on charts

Let smooth charts reach every reduced point of a prestack in groupoids smooth locally. A crystal
vanishes on an open part exactly when its restrictions to the charts vanish on the points of this
part that are smooth over them: the part meets each chart in the complement of the zeros of an
ideal, so it is reached by localisations of the charts.

## Main results

* `SatakeTheory.MainEquivalence.isZero_pullback_iff`: pullbacks that are zero.
* `SatakeTheory.MainEquivalence.isZero_of_forall_zeroOver`: zero crystals are seen on covers.
* `SatakeTheory.MainEquivalence.zeroOver_iff_vanishingOn`: open parts.
-/

universe u

open CategoryTheory Limits SSet InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsStatement
open SatakeTheory.CoarseFunctor.Frame SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

/-- Maps out of a point factor through its localisation at an element that they make invertible. -/
theorem exists_hom_away {k : Type u} [CommRing k] {X : ClassicalPrestack k} {a b c : X.obj}
    {m : a ⟶ b} {g : X.p.obj a} (e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj b)
    (hm : X.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom)
    {f : a ⟶ c} (hf : IsUnit ((X.p.map f).hom g)) : ∃ t : b ⟶ c, m ≫ t = f := by
  let l : CommAlgCat.of k (Localization.Away g) ⟶ X.p.obj c :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := (X.p.map f).hom)
      fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact hf.pow n)
  obtain ⟨t, -, ht⟩ := X.exists_factor m f (e.inv ≫ l) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  exact ⟨t, ht⟩

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **The pullback of a crystal is zero** exactly when the crystal vanishes over the points that
come from the source. -/
theorem isZero_pullback_iff {Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (N : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    IsZero ((StableHomotopy.map _ (isStableCategory_qcoh Z.deRham)
      (underlyingPullback (deRhamMap G))).obj N) ↔ ZeroOver (Set.range G.obj) N := by
  rw [isZero_iff_zeroOver_univ]
  have h := zeroOver_pullback_iff (G := G) (N := N) (O := Set.univ)
  rwa [Set.preimage_univ, Set.univ_inter] at h

/-- **A crystal is zero** if it vanishes over the points that come from a family of morphisms which
reaches every reduced point smooth locally. -/
theorem isZero_of_forall_zeroOver {ι : Type (u + 1)} {Z : ι → ClassicalPrestack k}
    (G : ∀ i, (Z i).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : ι) (z : (Z i).obj) (b : X.obj) (m : x ⟶ b), Nonempty ((G i).obj z ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {N : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hN : ∀ i, ZeroOver (Set.range (G i).obj) N) : IsZero N := by
  have := Prestack.quasicategory_qcoh (deRham X)
  obtain ⟨M, hM⟩ := HasZeroObject.zero (C := StableHomotopy (isStableCategory_qcoh X.deRham))
  suffices IsIso (hM.to_ N) from hM.of_iso (asIso (hM.to_ N)).symm
  generalize hM.to_ N = f
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq f
  refine (isInvertibleEdge_iff_isIso_class c).1
    (LanglandsSpectral.isInvertibleEdge_of_forall_dmodPullback G hG c fun i => ?_)
  have := Prestack.quasicategory_qcoh (deRham (Z i))
  refine (isInvertibleEdge_iff_isIso_class _).2 ?_
  have h₀ := (isZero_pullback_iff (G i) _).2 fun y _ => isZero_iff_zeroOver_univ.1 hM y trivial
  have h₁ := (isZero_pullback_iff (G i) _).2 (hN i)
  exact ⟨h₁.to_ _, h₀.eq_of_src _ _, h₁.eq_of_src _ _⟩

/-- Crystals that vanish over a class of points closed under maps are zero at its points. -/
theorem isZero_chartRestriction {U : ObjectProperty X.obj}
    (hU : ∀ {a b : X.obj}, (a ⟶ b) → U a → U b)
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} (hF : ZeroOver {a | U a} F) {c : X.obj}
    (hc : U c) : IsZero ((chartRestriction c).obj F) :=
  (isZero_pullback_iff (pointFunctor X (𝟙 (pointSpec c))) F).2 fun y ⟨z, hz⟩ => hF y (hz ▸
    hU ((sliceSection X (𝟙 (pointSpec c))).obj z).2.down hc)

/-- **Crystals that vanish on an open part are seen on charts** that reach every reduced point
smooth locally. -/
theorem zeroOver_iff_vanishingOn {Λ : Type (u + 1)} (a : Λ → X.obj)
    [∀ i, Algebra.Smooth k (X.p.obj (a i))]
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {U : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    ZeroOver {a | U a} F ↔ ∀ i, vanishingOn U (a i) ((chartRestriction (a i)).obj F) := by
  have h {b c : X.obj} (f : b ⟶ c) : Nonempty ((pointPullback f).obj ((chartRestriction b).obj F) ≅
      (chartRestriction c).obj F) := nonempty_iso_pointRestriction f F.as.as
  refine ⟨fun hF i c f _ hc => (isZero_chartRestriction hU.of_hom hF hc).of_iso (h f).some,
    fun hF => ?_⟩
  -- the points of the open part at which the crystal is zero reach it
  let J := {c : X.obj // U c ∧ IsZero ((chartRestriction c).obj F)}
  let ι := restrictPointsι X U hU.of_hom
  let G (c : J) := restrictPointsLift (P := U) (hP := hU.of_hom)
    (pointFunctor X (𝟙 (pointSpec c.1)))
    fun z => hU.of_hom ((sliceSection X (𝟙 (pointSpec c.1))).obj z).2.down c.2.1
  have h0 := isZero_of_forall_zeroOver G (N := (StableHomotopy.map _ (isStableCategory_qcoh _)
    (underlyingPullback (deRhamMap ι))).obj F) (fun x hx p => ?_) fun c y ⟨z, hz⟩ =>
      zeroOver_pullback_iff.2
        (fun y hy => (isZero_pullback_iff (pointFunctor X _) F).1 c.2.2 y hy.1)
        y ⟨z, congrArg ι.obj hz⟩
  · exact fun y hy => (isZero_pullback_iff ι F).1 h0 y ⟨⟨_, hy⟩, rfl⟩
  obtain ⟨i, b, m, ⟨g⟩, hm, q, rfl⟩ := ha x.obj hx p
  obtain ⟨I, hI⟩ := hU.exists_ideal (a i)
  obtain ⟨r, hr, hrq⟩ : ∃ r ∈ I, (X.p.map g).hom r ∉ q.asIdeal := by
    by_contra! h
    exact q.isPrime.ne_top (top_unique (((hI b g).1 (hU.of_hom m x.property)).ge.trans
      (Ideal.map_le_iff_le_comap.2 h)))
  obtain ⟨c, f, e, hf, hfs, -⟩ :=
    exists_away (a i) (q := PrimeSpectrum.comap (X.p.map g).hom.toRingHom q) (g := r) hrq
  obtain ⟨d, n, e', hn, hns, q', rfl⟩ := exists_away b (q := q) (g := (X.p.map g).hom r) hrq
  obtain ⟨t, -⟩ := exists_hom_away e hf (f := g ≫ n) (by
    rw [Functor.map_comp, hn]
    exact (IsLocalization.Away.algebraMap_isUnit ((X.p.map g).hom r)).map e'.hom.hom)
  have hc : U c := (hI c f).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr) (by
    rw [hf]
    exact (IsLocalization.Away.algebraMap_isUnit r).map e.hom.hom))
  obtain ⟨_, -, -⟩ := full_faithful_surjective_sliceToScheme X (𝟙 (pointSpec c))
  let w : (X.mapsFrom c).Elements := ⟨d, ULift.up t⟩
  let φ : (sliceSection X (𝟙 (pointSpec c))).obj
      ((sliceToScheme X (𝟙 (pointSpec c))).obj w) ⟶ w :=
    (sliceToScheme X (𝟙 (pointSpec c))).preimage
      (eqToHom (Functor.congr_obj (sliceSection_comp X (𝟙 (pointSpec c))) _))
  refine ⟨⟨c, hc, (hF i c f hfs hc).of_iso (h f).some.symm⟩,
    (sliceToScheme X (𝟙 (pointSpec c))).obj w, ⟨d, hU.of_hom t hc⟩, U.homMk (m ≫ n),
    ⟨U.homMk ((CategoryOfElements.π (X.mapsFrom c)).map φ)⟩, ?_, ?_⟩
  · change (X.p.map (m ≫ n)).hom.toRingHom.Smooth
    rw [Functor.map_comp]
    exact hm.comp hns
  · change _ ∈ Set.range (PrimeSpectrum.comap (X.p.map (m ≫ n)).hom.toRingHom)
    rw [Functor.map_comp]
    exact ⟨q', rfl⟩

end SatakeTheory.MainEquivalence
