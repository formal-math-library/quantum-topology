import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Regluing
import Canon.Lemmas.SatakeTheory.OpenWindow.DiscSeries
import Canon.Lemmas.LanglandsTheory.PuncturedDiscGraphs

/-!
# The curve as the complement of a moving point and the disc around it

In an affine open with a coordinate the disc around a moving point is that of power series over the
parameters in the coordinate less its value, and the punctured disc that of Laurent series.  With
the complement of the point they cover the curve.

## Main definitions

* `SatakeTheory.CoarseFunctor.pointCover`: the cover.

## Main results

* `SatakeTheory.CoarseFunctor.eq_of_isCoordinate`: points are determined by a coordinate and their
  values modulo a small ideal.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.CurveBridge LanglandsStatement
open LanglandsStatement.PuncturedDiscData
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}

section Unique

variable {T : CommAlgCat.{u} k} {q q' : testScheme T ⟶ X}

/-- A point in an affine open in terms of the values of functions. -/
theorem left_eq_curveValue (hV : IsAffineOpen V) (h : ⊤ ≤ q.left ⁻¹ᵁ V) :
    q.left = Spec.map (CommRingCat.ofHom (curveValue q h)) ≫ hV.fromSpec := by
  have h₁ := hV.SpecMap_appLE_fromSpec q.left (isAffineOpen_top (Spec (CommRingCat.of T))) h
  have h₂ : (isAffineOpen_top (Spec (CommRingCat.of T))).fromSpec =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have h₃ : Spec.map (Scheme.ΓSpecIso (CommRingCat.of T)).hom ≫
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv = 𝟙 _ := by
    rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  refine Eq.trans ?_ (congrArg (· ≫ hV.fromSpec) (Spec.map_comp (q.left.appLE V ⊤ h)
    (Scheme.ΓSpecIso (CommRingCat.of T)).hom).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (h₁.trans (congrArg (· ≫ q.left) h₂)).symm)
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.left) h₃).trans
    (Category.id_comp _))).symm

/-- Points in an affine open are determined by the values of functions. -/
theorem eq_of_curveValue (hV : IsAffineOpen V) (h : ⊤ ≤ q.left ⁻¹ᵁ V) (h' : ⊤ ≤ q'.left ⁻¹ᵁ V)
    (e : ∀ a, curveValue q h a = curveValue q' h' a) : q = q' :=
  Over.OverMorphism.ext (by rw [left_eq_curveValue hV h, left_eq_curveValue hV h', RingHom.ext e])

/-- **Points are determined by a coordinate and their values modulo a small ideal.** -/
theorem eq_of_isCoordinate (hV : IsAffineOpen V) {s : Γ(X.left, V)} (hs : IsCoordinate X.hom s)
    (h : ⊤ ≤ q.left ⁻¹ᵁ V) (h' : ⊤ ≤ q'.left ⁻¹ᵁ V) (e : curveValue q h s = curveValue q' h' s)
    (J : Ideal T) [IsHausdorff J T] (hJ : ∀ a, curveValue q h a - curveValue q' h' a ∈ J) :
    q = q' := by
  refine eq_of_curveValue hV h h' fun a => sub_eq_zero.1 ?_
  have key (n : ℕ) : ∀ a, curveValue q h a - curveValue q' h' a ∈ J ^ (n + 1) := by
    induction n with
    | zero => simpa using hJ
    | succ n ih =>
      let Q := T ⧸ J ^ (n + 2)
      let mk := Ideal.Quotient.mk (J ^ (n + 2))
      let _ : Module Γ(X.left, V) Q := Module.compHom _ (mk.comp (curveValue q h))
      let d : Γ(X.left, V) →+ Q := (mk.comp (curveValue q h)).toAddMonoidHom -
        (mk.comp (curveValue q' h')).toAddMonoidHom
      have hd (a) : d a = mk (curveValue q h a - curveValue q' h' a) := (map_sub mk _ _).symm
      intro a
      refine Ideal.Quotient.eq_zero_iff_mem.1 ((hd a).symm.trans (hs.eq_zero (d := d)
        (fun a b => ?_) (fun c => ?_) ?_ a))
      · change d (a * b) = mk (curveValue q h a) * d b + mk (curveValue q h b) * d a
        have h0 : (curveValue q h a - curveValue q' h' a) *
            (curveValue q h b - curveValue q' h' b) ∈
            J ^ (n + 2) := by
          have := Ideal.mul_mem_mul (ih a) (hJ b)
          rwa [← pow_succ] at this
        have h1 := Ideal.Quotient.eq_zero_iff_mem.2 h0
        rw [hd, hd, hd, ← map_mul, ← map_mul, ← map_add, ← sub_eq_zero, ← map_sub, ← neg_eq_zero,
          ← map_neg, ← h1]
        congr 1
        simp only [map_mul]
        ring
      · rw [hd, curveValue_constants, curveValue_constants, sub_self, map_zero]
      · rw [hd, e, sub_self, map_zero]
  refine IsHausdorff.haus (I := J) inferInstance _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  cases n with
  | zero => simp
  | succ n => exact key n a

end Unique

section Disc

variable {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X)

/-- The disc around a point. -/
abbrev onePoint : PuncturedDiscData X :=
  ⟨R, {x}, ∅, Finset.empty_subset _⟩

variable {x} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

include hx in
theorem isDiscIn_onePoint : OpenWindow.IsDiscIn V (onePoint x) where
  punctured := rfl
  card_points := Finset.card_singleton x
  le_preimage _ hq := (Finset.mem_singleton.1 hq).symm ▸ hx

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s)

/-- The parameters in the functions on the disc. -/
theorem restrictFunctions_algebraMap (c : R) :
    PointFibre.restrictFunctions (onePoint x) (algebraMap R _ c) = (onePoint x).baseHom c := by
  refine (PointFibre.restrictFunctions_apply (onePoint x) _).trans ?_
  exact (RingHom.congr_fun (LanglandsSpectral.baseHom_eq
    (isDiscInclusion_discInclusion (PointFibre.pointTuple (onePoint x)))) c).symm

include hx hV hs in
/-- **The functions on the disc around a point as power series** in the coordinate less its
value. -/
theorem exists_discRingEquiv :
    ∃ (e : discRing (PointFibre.pointTuple (onePoint x)) ≃ₐ[k] (R : Type u)⟦X⟧)
      (q : testScheme (CommAlgCat.of k (R : Type u)⟦X⟧) ⟶ X) (hq : ⊤ ≤ q.left ⁻¹ᵁ V),
      (algHomEquivSpec e.toAlgHom ≫ discι (PointFibre.pointTuple (onePoint x))) ≫ fst _ _ = q ∧
      (∀ c : R, e (algebraMap R _ c) = PowerSeries.C c) ∧
      (discKer (PointFibre.pointTuple (onePoint x)) 0).map e = Ideal.span {PowerSeries.X} ∧
      curveValue q hq s = PowerSeries.C (curveValue x hx s) + PowerSeries.X ∧
      ∀ a, PowerSeries.constantCoeff (curveValue q hq a) = curveValue x hx a := by
  have hD := isDiscIn_onePoint hx
  let φ := OpenWindow.openSeries hD hV hs
  have hφ := OpenWindow.openSeries_openCoordinate hD hV hs
  have hφ' := OpenWindow.openSeries_baseHom hD hV hs
  change φ _ = _ at hφ
  change ∀ c, φ _ = _ at hφ'
  clear_value φ
  let ρ := AlgEquiv.ofBijective (PointFibre.restrictFunctions (onePoint x))
    (PointFibre.bijective_restrictFunctions (onePoint x) rfl)
  have he (c : R) : (ρ.trans φ) (algebraMap R _ c) = PowerSeries.C c :=
    (congrArg φ (restrictFunctions_algebraMap c)).trans (hφ' c)
  let q : testScheme (CommAlgCat.of k (R : Type u)⟦X⟧) ⟶ X :=
    algHomEquivSpec φ.toAlgHom ≫ discCurvePoint (onePoint x)
  have hq : ⊤ ≤ q.left ⁻¹ᵁ V := fun p _ => le_preimage_discCurvePoint hD.le_preimage
    (trivial : (algHomEquivSpec φ.toAlgHom).left p ∈
      (⊤ : (testScheme (functionsFunctor.obj (onePoint x))).left.Opens))
  have hval (a) : φ (curveValue (discCurvePoint (onePoint x))
      (le_preimage_discCurvePoint hD.le_preimage) a) = curveValue q hq a :=
    map_curveValue (φ := CommAlgCat.ofHom φ.toAlgHom) rfl _ hq a
  have hpt : hD.point = x := Finset.mem_singleton.1 hD.point_mem
  have hptv (a) : curveValue hD.point hD.le_preimage_point a = curveValue x hx a :=
    map_curveValue (φ := 𝟙 R) ((congrArg (· ≫ _) (testHom_id R)).trans
      ((Category.id_comp _).trans hpt)) _ _ a
  refine ⟨ρ.trans φ, q, hq, ?_, he, ?_, ?_, ?_⟩
  · have h : algHomEquivSpec (ρ.trans φ).toAlgHom = algHomEquivSpec φ.toAlgHom ≫
        algHomEquivSpec (PointFibre.restrictFunctions (onePoint x)) :=
      algHomEquivSpec_comp φ.toAlgHom (PointFibre.restrictFunctions (onePoint x))
    refine (Category.assoc _ _ _).trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
      (congrArg (algHomEquivSpec φ.toAlgHom ≫ ·) ?_)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (PointFibre.algHomEquivSpec_restrictFunctions_comp (onePoint x))).trans ?_)
    obtain ⟨i, hi, hi'⟩ := exists_discCurvePoint_eq (onePoint x)
    obtain rfl := hi.unique (isDiscInclusion_discInclusion (PointFibre.pointTuple (onePoint x)))
    exact hi'.symm
  · refine Eq.trans (Ideal.map_map (PointFibre.restrictFunctions (onePoint x)).toRingHom
      φ.toAlgHom.toRingHom).symm ?_
    have h1 : (discKer (PointFibre.pointTuple (onePoint x)) 0).map
        (PointFibre.restrictFunctions (onePoint x)).toRingHom =
          LanglandsSpectral.graphsFunctionsIdeal (onePoint x) :=
      congrArg (Ideal.map · _) (RingHom.ext (PointFibre.restrictFunctions_apply (onePoint x)))
    rw [h1, OpenWindow.span_openCoordinate hD hV hs, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) hφ
  · rw [← hval]
    rw [OpenWindow.openCoordinate, map_sub, hφ', hptv, sub_eq_iff_eq_add'] at hφ
    exact hφ
  · intro a
    have h := curveValue_sub_mem hD.card_points hD.point_mem hV hD.le_preimage_point
      (le_preimage_discCurvePoint hD.le_preimage) a
    rw [OpenWindow.span_openCoordinate hD hV hs, Ideal.mem_span_singleton] at h
    have h1 := map_dvd φ h
    rw [hφ, map_sub, hφ', hval, hptv, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero,
      PowerSeries.constantCoeff_C] at h1
    exact h1

omit [IsAlgClosed k] in
/-- **The functions on the punctured disc as Laurent series.** -/
theorem exists_puncturedRingEquiv {I A : Type u} [Fintype I] [CommRing A] [Algebra k A]
    [IsAlgClosed k] {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
    (e : discRing y ≃ₐ[k] A⟦X⟧) (he : (discKer y 0).map e = Ideal.span {PowerSeries.X}) :
    ∃ e' : puncturedRing y ≃ₐ[k] A⸨X⸩, ∀ r,
      e' (algebraMap _ _ r) = LaurentSeries.ofPowerSeriesAlgHom k A (e r) := by
  let ϖ : discRing y := e.symm PowerSeries.X
  have hker : discKer y 0 = Ideal.span {ϖ} := by
    refine Eq.trans ?_ ((Ideal.map_span e.symm {PowerSeries.X}).trans
      (congrArg Ideal.span Set.image_singleton))
    rw [← he]
    refine (Ideal.map_id _).symm.trans ((congrArg (Ideal.map · _) ?_).trans
      (Ideal.map_map e.toAlgHom.toRingHom e.symm.toAlgHom.toRingHom).symm)
    exact RingHom.ext fun r => (e.symm_apply_apply r).symm
  have hU : (show (Spec (discRing y)).Opens from puncturedDisc y) = PrimeSpectrum.basicOpen ϖ := by
    refine TopologicalSpace.Opens.ext ?_
    refine Eq.trans ?_ (PrimeSpectrum.basicOpen_eq_zeroLocus_compl ϖ).symm
    change (PrimeSpectrum.zeroLocus (discKer y 0 : Set (discRing y)))ᶜ = _
    rw [hker, PrimeSpectrum.zeroLocus_span]
  have : IsLocalization.Away ϖ (puncturedRing y) := by
    have key : ∀ V : (Spec (discRing y)).Opens, V = PrimeSpectrum.basicOpen ϖ →
        IsLocalization.Away ϖ Γ(Spec (discRing y), V) := by
      rintro V rfl
      infer_instance
    exact key _ hU
  have hsub : (Submonoid.powers ϖ).map e.toRingEquiv.toMonoidHom =
      Submonoid.powers (PowerSeries.X : A⟦X⟧) :=
    (Submonoid.map_powers _ _).trans (congrArg _ (e.apply_symm_apply _))
  let ψ := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers ϖ)
    (puncturedRing y) A⸨X⸩ e.toRingEquiv hsub
  have hψ (r) : ψ (algebraMap _ _ r) = LaurentSeries.ofPowerSeriesAlgHom k A (e r) :=
    (IsLocalization.ringEquivOfRingEquiv_eq hsub r).trans rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := ψ) fun c => ?_, hψ⟩
  rw [IsScalarTower.algebraMap_apply k (discRing y) (puncturedRing y), hψ, e.commutes,
    AlgHom.commutes]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The disc and the punctured disc may be replaced by isomorphic ones. -/
theorem isPullback_hasGlueCharts {Y U D D' P P' : Over (Spec (.of k))} {a : P ⟶ U} {b : P ⟶ D}
    {j : U ⟶ Y} {i : D ⟶ Y} (hP : IsPullback a b j i)
    (hg : BeilinsonDrinfeldGrassmannian.HasGlueCharts j i) (d : D' ⟶ D) [IsIso d] (p : P' ⟶ P)
    [IsIso p] {b' : P' ⟶ D'} (w : p ≫ b = b' ≫ d) : IsPullback (p ≫ a) b' j (d ≫ i) ∧
      BeilinsonDrinfeldGrassmannian.HasGlueCharts j (d ≫ i) := by
  refine ⟨hP.of_iso (asIso p).symm (Iso.refl _) (asIso d).symm (Iso.refl _) (by simp) ?_ (by simp)
    (by simp), ?_⟩
  · rw [Iso.symm_hom, asIso_inv, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, Category.assoc, ← w,
      IsIso.inv_hom_id_assoc]
  · have : IsOpenImmersion (𝟙 Y : Y ⟶ Y).left := by
      rw [Over.id_left]
      infer_instance
    exact hg.of_isPullback (c₀ := 𝟙 _) (pU := 𝟙 _) (pD := d) (IsPullback.of_horiz_isIso ⟨by simp⟩)
      (IsPullback.of_horiz_isIso ⟨by simp⟩)

/-- The functions on the disc around a point as power series. -/
def discRingEquiv : discRing (PointFibre.pointTuple (onePoint x)) ≃ₐ[k] (R : Type u)⟦X⟧ :=
  (exists_discRingEquiv hx hV hs).choose

/-- The disc as a point of the curve. -/
def discPoint : testScheme (CommAlgCat.of k (R : Type u)⟦X⟧) ⟶ X :=
  (exists_discRingEquiv hx hV hs).choose_spec.choose

/-- It lies in the open. -/
theorem le_preimage_discPoint : ⊤ ≤ (discPoint hx hV hs).left ⁻¹ᵁ V :=
  (exists_discRingEquiv hx hV hs).choose_spec.choose_spec.choose

/-- The functions on the punctured disc as Laurent series. -/
def puncturedRingEquiv :
    puncturedRing (PointFibre.pointTuple (onePoint x)) ≃ₐ[k] (R : Type u)⸨X⸩ :=
  (exists_puncturedRingEquiv (discRingEquiv hx hV hs)
    (exists_discRingEquiv hx hV hs).choose_spec.choose_spec.choose_spec.2.2.1).choose

instance : IsIso (algHomEquivSpec (discRingEquiv hx hV hs).toAlgHom) :=
  PointFibre.isIso_algHomEquivSpec _

instance : IsIso (algHomEquivSpec (puncturedRingEquiv hx hV hs).toAlgHom) :=
  PointFibre.isIso_algHomEquivSpec _

/-- The Laurent series extend the power series. -/
theorem puncturedRingEquiv_comp : algHomEquivSpec (puncturedRingEquiv hx hV hs).toAlgHom ≫
      puncturedι (PointFibre.pointTuple (onePoint x)) =
    algHomEquivSpec (LaurentSeries.ofPowerSeriesAlgHom k R) ≫
      algHomEquivSpec (discRingEquiv hx hV hs).toAlgHom := by
  refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans (congrArg algHomEquivSpec ?_)
    (algHomEquivSpec_comp _ _))
  exact AlgHom.ext (exists_puncturedRingEquiv (discRingEquiv hx hV hs)
    (exists_discRingEquiv hx hV hs).choose_spec.choose_spec.choose_spec.2.2.1).choose_spec

/-- **The curve is covered by the complement of a moving point and the disc around it.** -/
def pointCover : DiscCover (X ⊗ testScheme R) where
  off := graphsComplement (PointFibre.pointTuple (onePoint x))
  disc := discOver k R
  punctured := puncturedDiscOver k R
  offι := graphsComplementι _
  discι := algHomEquivSpec (discRingEquiv hx hV hs).toAlgHom ≫
    discι (PointFibre.pointTuple (onePoint x))
  toOff := algHomEquivSpec (puncturedRingEquiv hx hV hs).toAlgHom ≫ puncturedToComplement _
  toDisc := puncturedDiscInclusion k R
  isPullback := (isPullback_hasGlueCharts
    (isPullback_puncturedToComplement (PointFibre.pointTuple (onePoint x)))
    (hasGlueCharts_discι (PointFibre.pointTuple (onePoint x))) _ _
    (puncturedRingEquiv_comp hx hV hs)).1
  hasGlueCharts := (isPullback_hasGlueCharts
    (isPullback_puncturedToComplement (PointFibre.pointTuple (onePoint x)))
    (hasGlueCharts_discι (PointFibre.pointTuple (onePoint x))) _ _
    (puncturedRingEquiv_comp hx hV hs)).2

/-- The disc in the curve. -/
theorem pointCover_discι_fst :
    (pointCover hx hV hs).discι ≫ fst X (testScheme R) = discPoint hx hV hs :=
  (exists_discRingEquiv hx hV hs).choose_spec.choose_spec.choose_spec.1

/-- The disc lies over the parameters. -/
theorem pointCover_discι_snd : (pointCover hx hV hs).discι ≫ snd X (testScheme R) =
    algHomEquivSpec (IsScalarTower.toAlgHom k R (R : Type u)⟦X⟧) := by
  have h₁ : discι (PointFibre.pointTuple (onePoint x)) ≫ snd X (testScheme R) =
      algHomEquivSpec (IsScalarTower.toAlgHom k R
        (discRing (PointFibre.pointTuple (onePoint x)))) :=
    Over.OverMorphism.ext (SpecMap_discParamMap
      (discInclusion (PointFibre.pointTuple (onePoint x)))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
    ((algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun c => ?_))))
  exact (exists_discRingEquiv hx hV hs).choose_spec.choose_spec.choose_spec.2.1 c

/-- The coordinate on the disc. -/
theorem curveValue_discPoint_coordinate :
    curveValue (discPoint hx hV hs) (le_preimage_discPoint hx hV hs) s =
      PowerSeries.C (curveValue x hx s) + PowerSeries.X :=
  (exists_discRingEquiv hx hV hs).choose_spec.choose_spec.choose_spec.2.2.2.1

/-- The centre of the disc is the point. -/
theorem constantCoeff_curveValue_discPoint (a : Γ(X.left, V)) :
    PowerSeries.constantCoeff (curveValue (discPoint hx hV hs) (le_preimage_discPoint hx hV hs) a) =
      curveValue x hx a :=
  (exists_discRingEquiv hx hV hs).choose_spec.choose_spec.choose_spec.2.2.2.2 a

end Disc

end SatakeTheory.CoarseFunctor
