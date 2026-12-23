import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Support

/-!
# The trace of the projective line and of products

On the projective line the complement of a rational point is an affine line, without first
cohomology, so the class of the point splits off and gives a trace. The traces of two varieties
give one of their product, by base change along the projections.

## Main results

* `SatakeTheory.TraceOperations.hasTrace_line`
* `SatakeTheory.TraceOperations.hasTrace_prod`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory.TraceOperations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H) {X Y : SmoothVariety k}

/-- A map from the unit object whose cofibre has no sections in degree minus one has a
retraction. -/
theorem exists_retraction {T : Triangle (H point)} (hT : T ∈ distTriang (H point))
    (e : T.obj₁ ≅ O.unitObject) (h : Subsingleton (O.unitObject ⟶ T.obj₃⟦(-1 : ℤ)⟧)) :
    ∃ r : T.obj₂ ⟶ O.unitObject, T.mor₁ ≫ r = e.hom := by
  have h0 : (T.invRotate).mor₁ ≫ e.hom = 0 := by_contra fun hne => by
    obtain ⟨ξ, hξ⟩ := O.exists_comp_ne_zero _ hne
    exact hξ (by rw [show ξ = 0 from h.elim ξ 0, zero_comp])
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ T.invRotate (inv_rot_of_distTriang _ hT) e.hom h0
  exact ⟨r, hr.symm⟩

/-- The first cohomology of a variety isomorphic to the affine line vanishes. -/
theorem subsingleton_hom_shift_of_isIso (φ : affineLineVariety ⟶ X) [IsIso φ] :
    Subsingleton (O.constant X ⟶ (O.constant X)⟦(1 : ℤ)⟧) := by
  have : (O.pull φ ⋙ O.pull (inv φ)).Faithful := Functor.Faithful.of_iso
    ((O.nonempty_pullComp_eq (inv φ) φ (IsIso.inv_hom_id φ)).some ≪≫ (O.pull_id X).some).symm
  have := Functor.Faithful.of_comp (O.pull φ) (O.pull (inv φ))
  obtain ⟨e⟩ := O.nonempty_pull_constant φ
  have := O.subsingleton_hom_shift_affineLine
  have : Subsingleton ((O.pull φ).obj (O.constant X) ⟶
      (O.pull φ).obj ((O.constant X)⟦(1 : ℤ)⟧)) :=
    (Iso.homCongr e (((O.pull φ).commShiftIso (1 : ℤ)).app (O.constant X) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso e)).subsingleton
  exact Function.Injective.subsingleton (f := (O.pull φ).map) (O.pull φ).map_injective

/-- The projective line has a rational point. -/
theorem exists_point_line : Nonempty (point ⟶ lineVariety (k := k)) := by
  let p : Spec (.of k) ⟶ (projectiveLine k).left := Spec.map
    (CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 => (0 : k))) ≫ projectiveLine.chart k 0
  refine ⟨ObjectProperty.homMk (Over.homMk p ?_)⟩
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (projectiveLine.chart_hom k 0)).trans ?_)
  refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_id _))
  exact CommRingCat.hom_ext (RingHom.ext fun a => MvPolynomial.eval_C a)

/-- The complement of a rational point of the projective line is an affine line. -/
theorem exists_affineLine_iso (a : point ⟶ lineVariety (k := k)) :
    ∃ (U : (lineVariety (k := k)).obj.left.Opens)
      (φ : affineLineVariety ⟶ restrictOpen lineVariety U),
      IsIso φ ∧ (U : Set (lineVariety (k := k)).obj.left) = (Set.range (toSchemeHom a))ᶜ := by
  obtain ⟨j, _, hj, hrange⟩ := projectiveLine.exists_affineLine_compl_point k (toSchemeHom a)
    (Over.w a.hom)
  let φ : affineLineVariety ⟶ restrictOpen lineVariety j.opensRange :=
    ObjectProperty.homMk (Over.homMk j.isoOpensRange.hom (by
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ (projectiveLine k).hom) j.isoOpensRange_hom_ι).trans hj))
  have : IsIso ((Over.forget _).map φ.hom) :=
    inferInstanceAs (IsIso j.isoOpensRange.hom)
  have : IsIso φ.hom := isIso_of_reflects_iso φ.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map φ) := ‹IsIso φ.hom›
  refine ⟨j.opensRange, φ, isIso_of_fully_faithful (ObjectProperty.ι _) φ, ?_⟩
  ext z
  refine (hrange z).trans ⟨?_, fun h h' => h ⟨default,
    (congrArg (toSchemeHom a) (Subsingleton.elim _ _)).trans h'.symm⟩⟩
  rintro h ⟨p, rfl⟩
  exact h (congrArg _ (Subsingleton.elim _ _))

/-- **The trace of the projective line.** -/
theorem hasTrace_line [IsIntegral (lineVariety (k := k)).obj.left] :
    O.HasTrace (lineVariety (k := k)) := by
  let X := lineVariety (k := k)
  let p := toPoint X
  have hp : SmoothOfRelativeDimension 1 (toSchemeHom p) :=
    projectiveLine.smoothOfRelativeDimension_hom k
  obtain ⟨a⟩ := exists_point_line (k := k)
  obtain ⟨U, φ, _, hU⟩ := exists_affineLine_iso a
  let j := openInclusion X U
  let q := toPoint (restrictOpen X U)
  obtain ⟨K, κ, δ, hT, hK, hκ⟩ := O.exists_supportPart U (O.constant X)
  -- the support part is the unit object at the point
  have hsupp : IsIso ((O.closedAdj a inferInstance).counit.app K) :=
    O.isIso_counit_app_of_points a fun y hy =>
      O.isZero_pull_of_vanishesOn hK y (hU.ge hy)
  have : IsIso ((O.pull a).map κ) :=
    hκ a fun h => hU.le h ⟨default, congrArg _ (Subsingleton.elim _ _)⟩
  let eK : (O.push a).obj O.unitObject ≅ K := (O.push a).mapIso
      (asIso ((O.pull a).map κ) ≪≫ (O.nonempty_pull_constant_point a).some).symm ≪≫
    asIso ((O.closedAdj a inferInstance).counit.app K)
  let e₁ : (O.push p).obj K ≅ O.unitObject :=
    (O.push p).mapIso eK.symm ≪≫ (O.nonempty_push_toPoint_push a O.unitObject).some
  -- the complement has no sections in degree minus one
  have hW : Subsingleton (O.unitObject ⟶ ((O.push p).obj ((O.push j).obj
      ((O.pull j).obj (O.constant X))))⟦(-1 : ℤ)⟧) := by
    have hq : SmoothOfRelativeDimension 1 (toSchemeHom q) := by
      rw [show q = j ≫ p from (eq_toPoint _).symm]
      exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (toSchemeHom j ≫ toSchemeHom p))
    let e : ((O.push p).obj ((O.push j).obj ((O.pull j).obj (O.constant X))))⟦(-1 : ℤ)⟧ ≅
        (O.push q).obj ((O.constant (restrictOpen X U))⟦(-1 : ℤ)⟧) :=
      (shiftFunctor _ (-1 : ℤ)).mapIso
        ((O.nonempty_pushComp_smooth j p (eq_toPoint _) 0 1).some.app _ ≪≫
          (O.push q).mapIso (O.nonempty_pull_constant j).some) ≪≫
        (((O.push q).commShiftIso (-1 : ℤ)).app _).symm
    have := O.subsingleton_hom_shift_of_isIso φ
    let C := O.constant (restrictOpen X U)
    let s : (C⟦(1 : ℤ)⟧)⟦(-2 : ℤ)⟧ ≅ C⟦(-1 : ℤ)⟧ :=
      ((shiftFunctorAdd' (H (restrictOpen X U)) (1 : ℤ) (-2) (-1) rfl).app C).symm
    have : Subsingleton ((O.smoothPull q 1).obj O.unitObject ⟶ C⟦(-1 : ℤ)⟧) :=
      (Iso.homCongr (Iso.refl ((O.smoothPull q 1).obj O.unitObject)) s.symm).trans
        ((Functor.FullyFaithful.ofFullyFaithful
          (shiftFunctor (H (restrictOpen X U)) (-2 : ℤ))).homEquiv
            (X := C) (Y := C⟦(1 : ℤ)⟧)).symm |>.subsingleton
    exact ((Iso.homCongr (Iso.refl O.unitObject) e).trans
      ((O.smoothAdj q 1 hq).homEquiv _ _).symm).subsingleton
  obtain ⟨T, hTr⟩ := O.exists_retraction ((O.push p).map_distinguished _ hT) e₁ hW
  refine O.hasTrace_of_isIntegral 1 T a (eK.hom ≫ κ) fun h0 => O.id_unitObject_ne_zero ?_
  have h1 : (O.push p).map eK.hom ≫ e₁.hom = 0 := by
    rw [← hTr]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ T) ((O.push p).map_comp _ _).symm).trans h0
  rw [← cancel_epi ((O.nonempty_push_toPoint_push a O.unitObject).some.hom)]
  simpa [e₁, ← Functor.map_comp_assoc] using h1

/-- **The trace of a product.** -/
theorem hasTrace_prod {Q R : SmoothVariety k} (hQ : O.HasTrace Q) (hR : O.HasTrace R) (d e : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint Q))]
    [SmoothOfRelativeDimension e (toSchemeHom (toPoint R))] :
    O.HasTrace (pullbackVariety (toPoint Q) (toPoint R)) := by
  obtain ⟨TQ, hTQ⟩ := hQ
  obtain ⟨TR, hTR⟩ := hR
  have : Smooth (toSchemeHom (toPoint R)) := SmoothOfRelativeDimension.smooth e _
  let P := pullbackVariety (toPoint Q) (toPoint R)
  let π : P ⟶ Q := pullbackFst (toPoint Q) (toPoint R)
  let ρ : P ⟶ R := pullbackSnd (toPoint Q) (toPoint R)
  have h : IsPullback (toSchemeHom ρ) (toSchemeHom π) (toSchemeHom (toPoint R))
      (toSchemeHom (toPoint Q)) := (isPullback_pullbackVariety (toPoint Q) (toPoint R)).flip
  have hπ : SmoothOfRelativeDimension e (toSchemeHom π) :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange e
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension e) h ‹_›
  obtain ⟨bc⟩ := O.nonempty_baseChange ρ π (toPoint R) (toPoint Q) e h
  obtain ⟨ec⟩ := O.nonempty_pull_constant ρ
  let μ : (O.push π).obj (O.constant P) ⟶ O.constant Q :=
    (O.push π).map ec.inv ≫ bc.inv.app (O.constant R) ≫ (O.pull (toPoint Q)).map TR
  let ν := (O.nonempty_pushComp_smooth π (toPoint Q) (eq_toPoint (π ≫ toPoint Q)) e d).some
  refine ⟨ν.inv.app _ ≫ (O.push (toPoint Q)).map μ ≫ TQ, fun x c' hc' => ?_⟩
  -- the point and its slice
  let q := x ≫ π
  let r := x ≫ ρ
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_lift (toPoint Q) (toPoint R) (𝟙 Q) (toPoint Q ≫ r)
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  have hσ := isClosedImmersion_of_comp_eq_id hσ₁
  have hqσ : q ≫ σ = x := by
    refine pullbackVariety_hom_ext ?_ ?_
    · rw [Category.assoc, hσ₁, Category.comp_id]
    · rw [Category.assoc, hσ₂, ← Category.assoc, eq_toPoint (q ≫ toPoint Q),
        ← eq_toPoint (𝟙 point), Category.id_comp]
  have hsq : IsPullback (toSchemeHom (toPoint Q)) (toSchemeHom σ) (toSchemeHom r)
      (toSchemeHom ρ) := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom hσ₂).symm h
    rw [show toSchemeHom σ ≫ toSchemeHom π = 𝟙 _ from congrArg toSchemeHom hσ₁,
      show toSchemeHom r ≫ toSchemeHom (toPoint R) = 𝟙 _ from
        congrArg toSchemeHom ((eq_toPoint (r ≫ toPoint R)).trans (eq_toPoint (𝟙 point)).symm)]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  let bσ := (O.nonempty_baseChange_closed (toPoint Q) σ r ρ hsq).some.app O.unitObject
  obtain ⟨a, ha⟩ := O.exists_point_hom_ne_zero q (O.nonempty_pull_constant_point q).some
  obtain ⟨cR, hcR⟩ := O.exists_point_hom_ne_zero r (O.nonempty_pull_constant_point r).some
  let pc := (O.nonempty_pushComp_eq q σ hqσ).some.app O.unitObject
  let c : (O.push x).obj O.unitObject ⟶ O.constant P :=
    pc.inv ≫ (O.push σ).map a ≫ bσ.inv ≫ (O.pull ρ).map cR ≫ ec.hom
  -- its direct image is the class of the image point
  have := O.isIso_of_iso_unitObject (O.nonempty_push_toPoint_push r O.unitObject).some
    (Iso.refl _) _ (hTR r cR hcR)
  have : (O.push σ ⋙ O.push π).Faithful := Functor.Faithful.of_iso
    ((O.pushComp σ π hσ).some ≪≫ eqToIso (congrArg O.push hσ₁) ≪≫ (O.push_id Q).some).symm
  have hc : (O.push π).map c ≫ μ ≠ 0 := fun h0 => ha <| by
    have hn : (O.push π).map ((O.pull ρ).map cR) ≫ bc.inv.app (O.constant R) =
        bc.inv.app _ ≫ (O.pull (toPoint Q)).map ((O.push (toPoint R)).map cR) :=
      bc.inv.naturality cR
    simp only [c, μ, Functor.map_comp, Category.assoc] at h0
    rw [← Functor.map_comp_assoc (O.push π) ec.hom ec.inv, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id,
      Category.id_comp, reassoc_of% hn, ← Functor.map_comp] at h0
    replace h0 := (cancel_epi ((O.push π).map pc.inv)).1 (h0.trans comp_zero.symm)
    apply (O.push σ ⋙ O.push π).map_injective
    rw [Functor.map_zero]
    refine (cancel_mono ((O.push π).map bσ.inv ≫ bc.inv.app _ ≫ (O.pull (toPoint Q)).map
      ((O.push (toPoint R)).map cR ≫ TR))).1 ?_
    rw [zero_comp]
    exact h0
  -- every class at the point is this one up to an automorphism
  have hc0 : c ≠ 0 := fun h0 => hc (by rw [h0, Functor.map_zero, zero_comp])
  obtain ⟨g, hg⟩ := O.exists_comp_eq_of_ne_zero x (O.nonempty_pull_constant_point x).some hc0 hc'
  have hcμ : (O.push π).map c' ≫ μ ≠ 0 := fun h0 => hc <| by
    rw [← hg, Functor.map_comp, Category.assoc] at h0
    exact (cancel_epi ((O.push π).map ((O.push x).map g.hom))).1 (h0.trans comp_zero.symm)
  let ψ := (O.nonempty_pushComp_eq x π (h := q) rfl).some.app O.unitObject
  have hQq : ψ.inv ≫ (O.push π).map c' ≫ μ ≠ 0 := fun h0 =>
    hcμ ((cancel_epi ψ.inv).1 (h0.trans comp_zero.symm))
  intro h0
  refine hTQ q _ hQq ?_
  have hn : ν.inv.app _ ≫ (O.push (toPoint Q)).map ((O.push π).map c') =
      (O.push (toPoint P)).map c' ≫ ν.inv.app (O.constant P) := (ν.inv.naturality c').symm
  rw [← reassoc_of% hn, ← Functor.map_comp_assoc] at h0
  rw [Functor.map_comp, Category.assoc, (cancel_epi (ν.inv.app _)).1 (h0.trans comp_zero.symm),
    comp_zero]

end SatakeTheory.TraceOperations
