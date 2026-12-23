import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.OpenLabels
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.WindowRestriction

/-!
# Perverse crystals on open parts

Perverse crystals on a prestack in groupoids restrict to perverse crystals on a part that contains
every point smooth locally, and on an affine open part.  So those on the Grassmannian of one point
restrict to its charted points over an affine open of the curve.

## Main results

* `SatakeTheory.hasChartBound_of_restrictPoints`: bounds of crystals extended from an open part.
* `SatakeTheory.exists_isPerverse_restrictPoints`: perverse crystals on an open part.
* `SatakeTheory.exists_isPerverse_restrictPoints_of_smoothLocal`: on a part that contains every point
  smooth locally.
* `SatakeTheory.OpenWindow.exists_isPerverse_openGrassmannian`,
  `SatakeTheory.OpenWindow.exists_isPerverse_chartedOpen`: over an open of the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat
  ClassicalLanglands SSet Simplicial Opposite LanglandsTheory
open DerivedGeometry.Prestack hiding deRhamMap evaluation
open DerivedGeometry.ClassicalPrestack (dmodPullback restrictPoints restrictPointsι deRhamMap)
open LanglandsTheory.Kashiwara (CutOut)
open LanglandsTheory.CrystalPoint (dgPoint)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}

/-- **Perverse crystals pull back** along maps that are injective on rational points when maps to
crystals with a bound come from maps to crystals with this bound. -/
theorem exists_isPerverse_pullback [IsAlgClosed k] (Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory)
    (hΦ : ∀ b b' : E.obj, Nonempty (E.p.obj b ≅ CommAlgCat.of k k) →
      Nonempty (Φ.obj b ≅ Φ.obj b') → Nonempty (b ≅ b'))
    {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (h : ∀ K, HasChartBound E (-n - 1) K → ∃ N, HasChartBound P (-n - 1) N ∧
      (Subsingleton (hoObj J ⟶ hoObj N) →
        Subsingleton (hoObj ((dmodPullback Φ).app _ J) ⟶ hoObj K)))
    (hJ : ∃ T, IsShift _ n J T ∧ IsPerverse P T) :
    ∃ T, IsShift _ n ((dmodPullback Φ).app _ J) T ∧ IsPerverse E T := by
  obtain ⟨s, rfl⟩ : ∃ s, n = -s := ⟨-n, (neg_neg n).symm⟩
  rw [neg_neg] at h
  obtain ⟨hb, hm⟩ := exists_isShift_isPerverse_iff.1 hJ
  refine exists_isShift_isPerverse_iff.2 ⟨hb.pullback Φ hΦ, fun K hK => ?_⟩
  obtain ⟨N, hN, hJN⟩ := h K hK
  exact hJN (hm N hN)

omit [CharZero k] in
/-- Points of a part are isomorphic when they are in the prestack. -/
theorem nonempty_iso_of_restrictPointsι {R : ObjectProperty P.obj}
    (hR : ∀ {a b : P.obj}, (a ⟶ b) → R a → R b) (b b' : (restrictPoints P R hR).obj)
    (h : Nonempty ((restrictPointsι P R hR).obj b ≅ (restrictPointsι P R hR).obj b')) :
    Nonempty (b ≅ b') :=
  h.map fun i => R.ι.preimageIso i

/-- **Perverse crystals on a part that contains every point smooth locally.** -/
theorem exists_isPerverse_restrictPoints_of_smoothLocal [IsAlgClosed k] {R : ObjectProperty P.obj}
    (hR : ∀ {a b : P.obj}, (a ⟶ b) → R a → R b) (h : OneLabel.HoldsSmoothLocally R)
    {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hJ : ∃ T, IsShift _ n J T ∧ IsPerverse P T) :
    ∃ T, IsShift _ n ((dmodPullback (restrictPointsι P R hR)).app _ J) T ∧
      IsPerverse (restrictPoints P R hR) T := by
  have hΦ := fun b b' (_ : Nonempty ((restrictPoints P R hR).p.obj b ≅ CommAlgCat.of k k)) =>
    nonempty_iso_of_restrictPointsι hR b b'
  have hE : (hoPullback (restrictPointsι P R hR)).IsEquivalence := isEquivalence_hoFunctor_map
    (OneLabel.isEquivalence_dmodPullback_restrictPointsι hR h)
  have hL : LiftsSmoothLocally (restrictPointsι P R hR) := fun a _ p =>
    have ⟨y, m, hy, hm⟩ := h a p
    ⟨⟨y, hy⟩, m, hm⟩
  refine exists_isPerverse_pullback _ hΦ (fun K hK => ?_) hJ
  let i := (hoPullback (restrictPointsι P R hR)).objObjPreimageIso (hoObj K)
  refine ⟨((hoPullback (restrictPointsι P R hR)).objPreimage (hoObj K)).as.as,
    (hL.hasChartBound_pullback_iff fun _ => hasFiniteRationalFibres_obj _ hΦ).1
      (hK.of_retract (Retract.ofIso i)), fun hs => ⟨fun f g => ?_⟩⟩
  obtain ⟨f', hf⟩ := (hoPullback (restrictPointsι P R hR)).map_surjective (X := hoObj J) (f ≫ i.inv)
  obtain ⟨g', hg⟩ := (hoPullback (restrictPointsι P R hR)).map_surjective (X := hoObj J) (g ≫ i.inv)
  exact (cancel_mono i.inv).1 (hf.symm.trans ((congrArg _ (hs.elim f' g')).trans hg))

variable {S O : Set P.obj} (h : CutOut P S O) (hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O → b ∈ O)

include h

/-- **Bounds at charts are seen on an open part** for crystals without homology on the
complement. -/
theorem hasChartBound_of_restrictPoints [IsAlgClosed k] {N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    {s : ℤ} (hN : Tori.AcyclicOver (𝟙 P.deRham) S (hoObj N))
    (hb : HasChartBound (restrictPoints P (· ∈ O) hO) s
      ((dmodPullback (restrictPointsι P (· ∈ O) hO)).app _ N)) : HasChartBound P s N := by
  refine fun _ _ hz _ hn => valueVanishes_of_lifts N s (fun a hdom hft hfin => ?_) hz hn
  obtain ⟨t, ht⟩ := h a inferInstance
  by_cases h0 : ∀ x ∈ t, x = 0
  · refine .inl fun w φ hw _ n => hN _ ?_ n
    let _ : Field w.alg := hw.toField
    have hw' : IsField (P.p.obj w.pt) := (CommAlgCat.algEquivOfIso (eqToIso w.p_pt ≪≫
      resolvedReductionOfReduced (k := k) w.alg)).toMulEquiv.isField hw
    have := hw'.isDomain
    have hS : ClassicalPrestack.classicalPointAt (dgPoint w) ∈ S := by
      rw [classicalPointAt_dgPoint]
      exact (ht w.pt φ inferInstance).1.2 fun x hx => by rw [h0 x hx, map_zero]
    exact hS
  · push Not at h0
    obtain ⟨x, hx, hx0⟩ := h0
    have hx' := powers_le_nonZeroDivisors_of_noZeroDivisors hx0
    have : IsDomain (Localization.Away x) := IsLocalization.isDomain_localization hx'
    obtain ⟨b, φ, e, hφ, hsm, q, hq⟩ := OneLabel.exists_smooth_map a
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (P.p.obj a) (Localization.Away x)))
      (RingHom.smooth_algebraMap.2
        (inferInstanceAs (Algebra.Smooth (P.p.obj a) (Localization.Away x))))
      ⟨⊥, Ideal.isPrime_bot⟩
    have hb' : _root_.IsReduced (P.p.obj b) :=
      e ▸ inferInstanceAs (_root_.IsReduced (Localization.Away x))
    have hbO : b ∈ O := (ht b φ hb').2.2 (Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨x, hx, rfl⟩) (by
        rw [hφ]
        exact (IsLocalization.Away.algebraMap_isUnit x).map (eqToHom e).hom))
    obtain ⟨c, m, h₁, h₂, h₃, h₄, h₅⟩ := exists_quasiFinite_lift (restrictPointsι P (· ∈ O) hO)
      hdom hft hfin (b := ⟨b, hbO⟩) φ (.of_finitePresentation hsm.finitePresentation) (q := q)
      ((congrArg PrimeSpectrum.asIdeal hq).trans ((RingHom.injective_iff_ker_eq_bot _).1
        (IsLocalization.injective (Localization.Away x) hx')))
    exact .inr ⟨_, restrictPointsι P (· ∈ O) hO, c, m, h₁, h₂, h₃, h₄, h₅, hb⟩

variable (haff : IsAffineMorphism (dgPointsMap (subprestackMap P.deRham
  (subprestack.preimage_closed h.deRhamSet_open_closed (𝟙 P.deRham)))))

include haff

/-- **Perverse crystals on an affine open part.** -/
theorem exists_isPerverse_restrictPoints [IsAlgClosed k] {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    {n : ℤ} (hJ : ∃ T, IsShift _ n J T ∧ IsPerverse P T) :
    ∃ T, IsShift _ n ((dmodPullback (restrictPointsι P (· ∈ O) hO)).app _ J) T ∧
      IsPerverse (restrictPoints P (· ∈ O) hO) T := by
  obtain ⟨_, _, _, _, _, _, -, _, -⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨R, adj, _, _, hR⟩ := exists_rightAdjoint_open (t := 𝟙 P.deRham) h haff
  obtain ⟨e, he⟩ : ∃ e : (restrictPoints P (· ∈ O) hO).deRham ≅ subprestack P.deRham
      (subprestack.preimage_closed h.deRhamSet_open_closed (𝟙 P.deRham)),
      e.hom ≫ subprestackMap _ _ = deRhamMap (restrictPointsι P (· ∈ O) hO) :=
    exists_iso_deRham_restrictPoints hO h.deRhamSet_open_closed
  have := isEquivalence_sheafPullback_of_isIso e.hom
  refine exists_isPerverse_pullback _ (fun b b' _ => nonempty_iso_of_restrictPointsι hO b b')
    (fun K hK => ?_) hJ
  have key : ∀ G : qcohHo.obj (op P.deRham) ⥤ _,
      G = restrictOver (𝟙 P.deRham) h.deRhamSet_open_closed ⋙ sheafPullback e.hom →
        ∃ N, Tori.AcyclicOver (𝟙 P.deRham) S N ∧ Nonempty (G.obj N ≅ hoObj K) ∧
          (Subsingleton (hoObj J ⟶ N) → Subsingleton (G.obj (hoObj J) ⟶ hoObj K)) := by
    rintro _ rfl
    let K₀ := (sheafPullback e.hom).objPreimage (hoObj K)
    let i : (sheafPullback e.hom).obj K₀ ≅ hoObj K := (sheafPullback e.hom).objObjPreimageIso _
    refine ⟨R.obj K₀, hR K₀, ⟨(sheafPullback e.hom).mapIso (asIso (adj.counit.app K₀)) ≪≫ i⟩,
      fun hs => ?_⟩
    exact @Equiv.subsingleton _ _ ((Iso.homCongr (Iso.refl _) i).symm.trans
      ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback e.hom)).homEquiv.symm.trans
        (adj.homEquiv _ _))) hs
  obtain ⟨N, hN, ⟨i⟩, hs⟩ := key (sheafPullback (deRhamMap (restrictPointsι P (· ∈ O) hO)))
    ((congrArg sheafPullback he.symm).trans (sheafPullback_comp _ _))
  exact ⟨N.as.as, hasChartBound_of_restrictPoints h hO hN (hK.of_retract (Retract.ofIso i)), hs⟩

end SatakeTheory

namespace SatakeTheory.OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  (hV : IsAffineOpen V) (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

include hV

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **Perverse crystals on the Grassmannian of one point restrict to perverse crystals** over an
affine open of the curve. -/
theorem exists_isPerverse_openGrassmannian
    {J : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hJ : ∃ T, IsShift _ n J T ∧ IsPerverse (grassmannianGerbe k H X 0) T) :
    ∃ T, IsShift _ n ((dmodPullback (openGrassmannianι H V)).app _ J) T ∧
      IsPerverse (openGrassmannian H V) T := by
  let x := grassmannianLabels k H X 0
  have hL : (· ∈ x.openLocus fun _ => V) =
      fun a : (grassmannianGerbe k H X 0).obj => IsLabelIn V a.obj := funext fun a => propext
    ⟨fun h i => have : Subsingleton (FactorisationOperation.Label a.obj.point.chain.operation) :=
        subsingleton_label ((grassmannianChains k H X).obj a)
      Subsingleton.elim _ i ▸ h (0 : Fin 1), fun h _ => h _⟩
  have key : ∀ L : ObjectProperty (grassmannianGerbe k H X 0).obj,
      (· ∈ x.openLocus fun _ => V) = L → ∀ hL : ∀ {a b}, (a ⟶ b) → L a → L b,
        ∃ T, IsShift _ n ((dmodPullback (restrictPointsι _ L hL)).app _ J) T ∧
          IsPerverse (restrictPoints _ L hL) T := by
    rintro _ rfl hL
    exact exists_isPerverse_restrictPoints (x.cutOut_openLocus fun _ => hV) hL
      (PointLabels.isAffineMorphism_openLocus (fun _ => hV) _) hJ
  exact key _ hL fun f h => h.of_hom f.hom

/-- **Perverse crystals on the Grassmannian of one point restrict to perverse crystals on its
charted points** over an affine open of the curve. -/
theorem exists_isPerverse_chartedOpen
    {J : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hJ : ∃ T, IsShift _ n J T ∧ IsPerverse (grassmannianGerbe k H X 0) T) :
    ∃ T, IsShift _ n ((dmodPullback (chartedOpenι hH 𝒜 F V)).app _ J) T ∧
      IsPerverse (chartedOpen V 𝒜 F hH) T := by
  have h := exists_isPerverse_restrictPoints_of_smoothLocal (isChartedIn.map hH (𝒜 := 𝒜) (F := F))
    (holdsSmoothLocally_isChartedIn hH) (exists_isPerverse_openGrassmannian hV hJ)
  rw [chartedOpenι, dmodPullback_comp_eq]
  exact h

end SatakeTheory.OpenWindow

end
