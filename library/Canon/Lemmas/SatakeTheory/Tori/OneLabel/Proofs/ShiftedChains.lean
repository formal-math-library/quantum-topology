import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ProductArrow
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedSection

/-!
# Universal arrows on the chains that shift the degrees

Let one Hecke colour with one label act on the module, for a torus.  Take an arrow of D-modules on
the chains with roots that is universal to pullback from the last bundle, with a source that does
not see the sign of the root at the start and vanishes at the chains that do not shift the degrees
by `l`.  Then the arrow is an isomorphism on the chains that shift the degrees by `l`.

## Main results

* `SatakeTheory.Tori.holdsSmoothLocally_hasDegrees`: bundles have degrees smooth locally.
* `SatakeTheory.Tori.isIso_map_finish_of_shift`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsStatement.ModuleOperation
open ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke AlgebraicGeometry SatakeTheory.OneLabel
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.Prestack (sheafPullback qcohHo pullbackClass sheafClass)

noncomputable section

namespace SatakeTheory.Tori

section Local

variable {k : Type u} [CommRing k] {V Y : ClassicalPrestack k} {P : ObjectProperty Y.obj}
  (hP : ∀ {a b : Y.obj}, (a ⟶ b) → P a → P b)

include hP in
/-- A property of points that holds smooth locally does so at the images under a morphism. -/
theorem holdsSmoothLocally_comap (h : HoldsSmoothLocally P)
    (S : V.toBasedCategory ⥤ᵇ Y.toBasedCategory) : HoldsSmoothLocally fun v => P (S.obj v) := by
  obtain ⟨⟨C, _, p⟩, hl, hc⟩ := V
  obtain ⟨F, hF⟩ := S
  change C ⥤ Y.obj at F
  change F ⋙ Y.p = p at hF
  subst hF
  intro x s
  obtain ⟨b, m, hb, hm, s', hs'⟩ := h (F.obj x) s
  obtain ⟨y, μ, e, hμ, hsm, hs⟩ := exists_smooth_map x (Y.p.map m) hm s'
  obtain ⟨θ, -, -⟩ := Y.existsUnique_factor m (F.map μ) (eqToHom e) hμ.symm
  exact ⟨y, μ, hP θ hb, hsm, hs' ▸ hs⟩

end Local

/-- A point of a part over a non-zero algebra is not off the part. -/
theorem not_offPart {k : Type u} [Field k] {Y : ClassicalPrestack k} {P : ObjectProperty Y.obj}
    (hP : ∀ {a b : Y.obj}, (a ⟶ b) → P a → P b) {a : Y.obj} (ha : Nontrivial (Y.p.obj a))
    (h : P a) : ¬ offPart P a := fun h' => by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Y.p.obj a)
  let := Ideal.Quotient.field m
  obtain ⟨b, φ, hφ⟩ := Y.exists_lift a (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m))
  have e : CommAlgCat.of k (Y.p.obj a ⧸ m) = Y.p.obj b :=
    (@IsHomLift.codomain_eq _ _ _ _ Y.p _ _ _ _ _ φ hφ).symm
  exact h' b φ (e ▸ inferInstanceAs (IsReduced (Y.p.obj a ⧸ m)))
    (e ▸ inferInstanceAs (Nontrivial (Y.p.obj a ⧸ m))) (hP φ h)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {r : ℕ}

/-- **Bundles have degrees smooth locally**, along finitely many characters. -/
theorem holdsSmoothLocally_hasDegrees (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)) :
    HoldsSmoothLocally (X := bunStack X (hopfGroup k H)) fun P => ∃ d, HasDegrees χ d P :=
  fun P p => by
    obtain ⟨n, e, he, h⟩ := exists_degrees_cover χ P
    obtain ⟨l, hl⟩ : ∃ l, e l ∉ p.asIdeal := by
      by_contra! hc
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (he.complete ▸ sum_mem fun i _ => hc i))
    let S := Localization.Away (e l)
    let f : (bunStack X (hopfGroup k H)).p.obj P ⟶ CommAlgCat.of k S :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k P.algebra S)
    obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap P.algebra S)) := by
      rw [PrimeSpectrum.localization_away_comap_range _ (e l)]
      exact hl
    obtain ⟨Q, m, E, hm, hs, hr⟩ := exists_smooth_map (X := bunStack X (hopfGroup k H)) P f
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
        (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (e l)))).2 q
    refine ⟨Q, m, h l Q m ((IsUnit.mul_eq_left ?_).1 ((he.idem l).map (BunPoint.Hom.map m).hom)),
      hs, hq ▸ hr⟩
    rw [show BunPoint.Hom.map m = f ≫ eqToHom E from hm]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) (e l)).map (eqToHom E).hom.toRingHom

section Universal

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {P : qcohHo.obj (op (deRham (rootedCurveFibre L (mapOperation h))))}
  {N : qcohHo.obj (op (deRham (rootedTuples L Z.size)))}
  {η : P ⟶ (sheafPullback (deRhamMap (endTuple L h))).obj N}
  (hη : (sheafPullback (deRhamMap (endTuple L h))).IsUniversalArrowTo η)
  [Quasicategory (Prestack.QCoh (rootedCurveFibre L (mapOperation h)).deRham : SSet.{u + 1})]
  (hP : ((rootedCurveFibre L (mapOperation h)).hoCentre (startCentre L (mapOperation h))).app P =
    𝟙 P)
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})
  (hone : ∃! j, Reaches (mapOperation h) a j) (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
  {l : Fin r → ℤ}
  (hoff : ∀ (c : (rootedCurveFibre L (mapOperation h)).obj) (d d' : Fin r → ℤ),
    Nontrivial ((rootedCurveFibre L (mapOperation h)).p.obj c) →
    HasDegrees (coordinate e) d ((cutFunctor (GlobalCut.start (mapOperation h))).obj
      ((forgetCurveRoots L (mapOperation h)).obj c)) →
    HasDegrees (coordinate e) d' ((cutFunctor (finish (mapOperation h))).obj
      ((forgetCurveRoots L (mapOperation h)).obj c)) → d' ≠ d + l → VanishesAt P c)

include hH hη hP ha hone hoff in
/-- **A universal arrow to the last bundle is an isomorphism on the chains that shift the degrees by
`l`**, if its source vanishes at the other ones. -/
theorem isIso_map_finish_of_shift {V : ClassicalPrestack k}
    (G : V.toBasedCategory ⥤ᵇ (rootedCurveFibre L (mapOperation h)).toBasedCategory)
    (hG : ∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate e) d ((cutFunctor (GlobalCut.start (mapOperation h))).obj
        ((forgetCurveRoots L (mapOperation h)).obj (G.obj v))) →
      HasDegrees (coordinate e) d' ((cutFunctor (finish (mapOperation h))).obj
        ((forgetCurveRoots L (mapOperation h)).obj (G.obj v))) → d' = d + l) :
    IsIso ((sheafPullback (deRhamMap G)).map η) := by
  let B := bunStack X (hopfGroup k H)
  let S (D : GlobalCut (mapOperation h)) :
      (rootedCurveFibre L (mapOperation h)).toBasedCategory ⥤ᵇ B.toBasedCategory :=
    (forgetCurveRoots L (mapOperation h)).comp (cutFunctor D)
  have hdeg := holdsSmoothLocally_hasDegrees (X := X) (coordinate e)
  have hstable : ∀ {b b' : B.obj}, (b ⟶ b') → (∃ d, HasDegrees (coordinate e) d b) →
      ∃ d, HasDegrees (coordinate e) d b' := fun m ⟨d, hd⟩ => ⟨d, hd.of_hom m⟩
  have hloc {V : ClassicalPrestack k} (G : V.toBasedCategory ⥤ᵇ
      (rootedCurveFibre L (mapOperation h)).toBasedCategory) (D : GlobalCut (mapOperation h)) :=
    holdsSmoothLocally_comap hstable hdeg (G.comp (S D))
  refine isIso_map_of_holdsSmoothLocally η G ((hloc G (GlobalCut.start _)).inf
    (fun m => hstable ((G.comp (S _)).map m)) (hloc G (finish _))) fun v ⟨⟨d, hd⟩, d', hd'⟩ hv => ?_
  have hv' : d' = d + l := hG v d d' hv hd hd'
  refine isIso_map_finish_of_hom hH hη hP ha hone e (fun {V'} G' hG' => ?_) hd
  refine isZero_obj_of_holdsSmoothLocally G' (hloc G' (GlobalCut.start _)) fun w ⟨d₁, hd₁⟩ hw => ?_
  obtain ⟨hoff', ⟨m⟩⟩ := hG' w
  have hw' : Nontrivial ((rootedCurveFibre L (mapOperation h)).p.obj (G'.obj w)) :=
    (G'.w_obj w).symm ▸ hw
  refine hoff (G'.obj w) d₁ d' hw' hd₁ (hd'.of_hom m) fun he => ?_
  obtain rfl : d₁ = d := add_right_cancel (he.symm.trans hv')
  exact not_offPart (k := k) (Y := B) (fun m h => HasDegrees.of_hom m h)
    (((S (GlobalCut.start _)).w_obj (G'.obj w)).symm ▸ hw') hd₁ hoff'

omit hη hP hoff
  [Quasicategory (Prestack.QCoh (rootedCurveFibre L (mapOperation h)).deRham : SSet.{u + 1})] in
include hH ha hone in
/-- **The value of a product on the chains that shift the degrees by `l`** is the product there, if
its first factor vanishes at the other chains. -/
theorem HasProductArrow.pullbackClass_of_shift {V : ClassicalPrestack k}
    {S : (rootedCurveFibre L (mapOperation h)).toBasedCategory ⥤ᵇ
      (rootedTuples L Z.size).toBasedCategory}
    {K : (Prestack.QCoh (rootedCurveFibre L (mapOperation h)).deRham : SSet.{u + 1}) _⦋0⦌}
    {M N : (Prestack.QCoh (rootedTuples L Z.size).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : HasProductArrow (startCentre L (mapOperation h)) S (endTuple L h)
      K M N)
    (hoff : ∀ (c : (rootedCurveFibre L (mapOperation h)).obj) (d d' : Fin r → ℤ),
      Nontrivial ((rootedCurveFibre L (mapOperation h)).p.obj c) →
      HasDegrees (coordinate e) d ((cutFunctor (GlobalCut.start (mapOperation h))).obj
        ((forgetCurveRoots L (mapOperation h)).obj c)) →
      HasDegrees (coordinate e) d' ((cutFunctor (finish (mapOperation h))).obj
        ((forgetCurveRoots L (mapOperation h)).obj c)) → d' ≠ d + l → VanishesAt (hoObj K) c)
    (G : V.toBasedCategory ⥤ᵇ (rootedCurveFibre L (mapOperation h)).toBasedCategory)
    (hG : ∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate e) d ((cutFunctor (GlobalCut.start (mapOperation h))).obj
        ((forgetCurveRoots L (mapOperation h)).obj (G.obj v))) →
      HasDegrees (coordinate e) d' ((cutFunctor (finish (mapOperation h))).obj
        ((forgetCurveRoots L (mapOperation h)).obj (G.obj v))) → d' = d + l) :
    pullbackClass (deRhamMap (G.comp (endTuple L h))) (sheafClass N) =
      pullbackClass (deRhamMap G) (sheafClass K) *
        pullbackClass (deRhamMap (G.comp S)) (sheafClass M) := by
  have := Prestack.quasicategory_qcoh (rootedCurveFibre L (mapOperation h)).deRham
  obtain ⟨P, η, hη, hP, hc⟩ := hK
  rw [pullbackClass_deRhamMap_comp, pullbackClass_deRhamMap_comp, ← map_mul, ← hc,
    pullbackClass_eq_of_isIso (isIso_map_finish_of_shift hH hη hP ha hone e
      (fun c d d' hn h₁ h₂ hd => (hoff c d d' hn h₁ h₂ hd).of_sheafClass_eq_mul hc) G hG)]

end Universal

end SatakeTheory.Tori

end
