import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FlatAdjunction
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.KashiwaraQuotient
import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulCoordinates
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Annihilated
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DerivedPart
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.KashiwaraNear
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.EquationPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RestrictionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartPresentation
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.TransferCharts

/-!
# The transfer bimodule of a closed immersion and its equations

Every point of a closed smooth subscheme has equations with dual derivations by which the transfer
bimodule is presented. So it is flat from the right, its tensor products are killed by powers of
the equations, and it is in the situation of Kashiwara's unit.

## Main results

* `SatakeTheory.ClosedImmersion.IsEquationPresentation`
* `SatakeTheory.ClosedImmersion.exists_isEquationPresentation`
* `SatakeTheory.ClosedImmersion.isStalkFlat_transferBimoduleLeft_of_isClosedImmersion`
* `SatakeTheory.ClosedImmersion.isPresentedByPullbacks_transferBimoduleLeft`
-/

noncomputable section

universe w w' w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakeTheory.ClosedImmersion

section

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient
open DerivedTensor (ringStalk)

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (j : Z ⟶ X)

section Chart

variable [IsImmersion j.left] {U : X.left.Opens} (hU : IsAffineOpen U)
  (hb : U ≤ j.left.coborderRange) {r d : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))

/-- For coordinates of `Z` induced from an adapted chart of `X` the pullback of functions
generates the transfer bimodule along the chart. -/
theorem generatesAlong_transferImmersionGenerator
    (hker : RingHom.ker (preimageSections j U) = c.subspaceIdeal)
    (c' : CoordinateSystem k Γ(Z.left, j.left ⁻¹ᵁ U) (Fin r))
    (hc' : ∀ i a, c'.deriv i (preimageSections j U a) =
      preimageSections j U (c.deriv (.inl i) a))
    (hnZ : j.left ⁻¹ᵁ U ≤ dimensionLocus Z r) (hnX : U ≤ dimensionLocus X (r + d)) :
    GeneratesAlong j (transferBimoduleLeft j) hU hb c (transferImmersionGenerator j c hU
      (isAffineOpen_preimage_of_le_coborderRange j hU hb) c' hnZ hnX) := by
  have hV := isAffineOpen_preimage_of_le_coborderRange j hU hb
  have hπ := surjective_preimageSections j hU hb
  have hloc := isLeftLocalizingOn_transferBimoduleLeft j hU (c.reindex finSumFinEquiv) hnX hV c'
    hnZ
  refine ⟨hker,
    smul_transferImmersionGenerator j c hU hV c' hnZ hnX,
    op_smul_transferImmersionGenerator j c hπ hU hV c' hnZ hnX hc',
    exists_smul_transferImmersionGenerator_eq j c hπ hU hV c' hnZ hnX,
    eq_zero_of_rightAction_transferImmersionGenerator j c hπ hU hV c' hnZ hnX,
    fun g t => ?_, fun g t ht => ?_⟩
  · obtain ⟨n, t', ht'⟩ := hloc.exists_lift g t
    refine ⟨n, t', ht'.trans (congrArg (· • t) ?_)⟩
    exact (map_pow (leftScalar j.left
      (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward j)) _ n).symm
  · obtain ⟨n, hn⟩ := hloc.exists_torsion g t ht
    refine ⟨n, (congrArg (· • t) ?_).trans hn⟩
    exact map_pow (leftScalar j.left
      (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward j)) g n

/-- The pullback of functions generates the transfer bimodule along an adapted chart. -/
theorem exists_generatesAlong_transferBimoduleLeft
    (hker : RingHom.ker (preimageSections j U) = c.subspaceIdeal) :
    ∃ e, GeneratesAlong j (transferBimoduleLeft j) hU hb c e := by
  have hV := isAffineOpen_preimage_of_le_coborderRange j hU hb
  obtain ⟨c', hc'⟩ :=
    exists_coordinateSystem_deriv j c (surjective_preimageSections j hU hb) hker
  have := smooth_sections (X := X) hU
  have := smooth_sections (X := Z) hV
  exact ⟨_, generatesAlong_transferImmersionGenerator j hU hb c hker c' hc'
    (le_dimensionLocus_of_coordinateSystem hV c')
    (le_dimensionLocus_of_coordinateSystem hU (c.reindex finSumFinEquiv))⟩

omit [Smooth Z.hom] [IsImmersion j.left] in
include hU in
/-- The coordinates cutting out a subspace are regular on the right on the operators. -/
theorem isRightRegular_mulOn_coord :
    RightQuotient.IsRightRegular fun l => mulOn X U (c.coord (.inr l)) := by
  let : Algebra ℚ Γ(X.left, U) := ((algebraMap k Γ(X.left, U)).comp (algebraMap ℚ k)).toAlgebra
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections (X := X) hU
  have h := RightQuotient.isRightRegular_coeff
    (differentialFrameOn X hU (c.reindex finSumFinEquiv)) (fun l => c.coord (.inr l))
    c.slice.isRightRegular_coord
  rwa [show (fun l => (differentialFrameOn X hU (c.reindex finSumFinEquiv)).coeff
      (c.coord (.inr l))) = fun l => mulOn X U (c.coord (.inr l)) from
    funext fun l => coe_differentialFrameOn_coeff X hU _ _] at h

omit [Smooth Z.hom] [IsImmersion j.left] in
include hU in
/-- The coordinates cutting out a subspace are regular on the right near every point. -/
theorem isLocallyRightRegular_mulOn_coord :
    IsLocallyRightRegular (differentialOperatorSheaf X) fun l => mulOn X U (c.coord (.inr l)) :=
  fun i V hV P hP x hx => by
    obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hV hx)
    refine ⟨X.left.basicOpen g, hgV, hxg, ?_⟩
    let := restrictionAlgebra X (X.left.basicOpen_le g)
    have := isScalarTower_restriction X (X.left.basicOpen_le g)
    have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
      hU.isLocalization_basicOpen g
    let R := differentialOperatorSheaf X
    let b : Fin d → R.obj.obj (op U) := fun l => mulOn X U (c.coord (.inr l))
    have hb' : resElts R b (X.left.basicOpen_le g) = fun l => mulOn X _
        ((c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)).coord (.inr l)) :=
      funext fun l => restrictOperators_mulOn (X.left.basicOpen_le g) (c.coord (.inr l))
    have hP' : resRing R hgV P * resElts R b (X.left.basicOpen_le g) i ∈
        RightQuotient.leftIdeal (resElts R b (X.left.basicOpen_le g)) i := by
      have h := leftIdeal_le_comap R b i hV hgV hP
      rwa [Submodule.mem_comap, show resLinear R hgV (P * resElts R b hV i) =
          resRing R hgV P * resElts R b (X.left.basicOpen_le g) i from
        (map_mul (resRing R hgV) _ _).trans
          (congrArg (_ * ·) (resRing_resRing R hV hgV (b i)))] at h
    rw [hb'] at hP' ⊢
    exact isRightRegular_mulOn_coord (hU.basicOpen g)
      (c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)) i _ hP'

/-- The dual derivations, as sections of `j⁻¹D_X`. -/
abbrev normalDerivationGerms :
    Fin d → (inverseImageRing j.left.base (differentialOperatorSheaf X).obj).obj.obj
      (op (j.left ⁻¹ᵁ U)) :=
  pullSections (f := j.left.base) (R := differentialOperatorSheaf X) (le_refl (j.left ⁻¹ᵁ U))
    fun l => (differentialFrameOn X hU (c.reindex finSumFinEquiv)).op (Fin.natAdd r l)

omit [Smooth X.hom] [Smooth Z.hom] [IsImmersion j.left] in
/-- The derivations are dual to the equations. -/
theorem normalDerivationGerms_mul_equationGerms (i l : Fin d) :
    normalDerivationGerms j hU c i * equationGerms j c l -
      equationGerms j c l * normalDerivationGerms j hU c i = if i = l then 1 else 0 := by
  let Φ := differentialFrameOn X hU (c.reindex finSumFinEquiv)
  have h : Φ.op (Fin.natAdd r i) * mulOn X U (c.coord (.inr l)) -
      mulOn X U (c.coord (.inr l)) * Φ.op (Fin.natAdd r i) =
        if i = l then 1 else 0 := by
    rw [← coe_differentialFrameOn_coeff X hU (c.reindex finSumFinEquiv), Φ.op_coeff,
      add_sub_cancel_left]
    have e := c.slice.der_coord (Fin.natAdd r i) l
    refine (congrArg Φ.coeff e).trans ?_
    rcases eq_or_ne i l with rfl | hne
    · rw [if_pos rfl, if_pos rfl, map_one]
    · rw [if_neg fun he => hne (Fin.natAdd_injective _ _ he), if_neg hne, map_zero]
  have e := congrArg (preimageGerms j (le_refl (j.left ⁻¹ᵁ U))) h
  rw [map_sub] at e
  refine Eq.trans ?_ (e.trans ?_)
  · exact congrArg₂ (· - ·) (RingHom.map_mul (preimageGerms j le_rfl) _ _).symm
      (RingHom.map_mul (preimageGerms j le_rfl) _ _).symm
  · split_ifs
    · exact map_one _
    · exact map_zero _

end Chart

/-- An affine open of `X` at a point `z` of `Z` with equations `h` of `Z` and sections `D` of
`j⁻¹D_X` dual to them, by which `D_{X←Z}` is presented at the generator `e` as in Kashiwara's
equivalence. -/
structure IsEquationPresentation {z : Z.left} {U : X.left.Opens} (hz : z ∈ j.left ⁻¹ᵁ U) {d : ℕ}
    (h : Fin d → Γ(X.left, U)) (e : (transferBimoduleLeft j).carrier.obj (op (j.left ⁻¹ᵁ U)))
    (D : Fin d → (inverseImageRing j.left.base (differentialOperatorSheaf X).obj).obj.obj
      (op (j.left ⁻¹ᵁ U))) : Prop where
  /-- The equations vanish on `Z`. -/
  notMem_basicOpen : ∀ l (w : Z.left), j.left w ∈ U → j.left w ∉ X.left.basicOpen (h l)
  /-- Off `Z` one of them is invertible. -/
  exists_mem_basicOpen : ∀ x ∈ U, x ∉ Set.range j.left → ∃ l, x ∈ X.left.basicOpen (h l)
  /-- Their germs are regular on the right. -/
  isLocallyRightRegular_functionGerms :
    IsLocallyRightRegular (inverseImageRing j.left.base (differentialOperatorSheaf X).obj)
      (functionGerms j h)
  /-- They present the bimodule. -/
  isPresentedBy : IsPresentedBy (transferBimoduleLeft j) e
    (functionGerms j h)
  /-- The derivations commute. -/
  commute : ∀ i l, Commute (D i) (D l)
  /-- The derivations are dual to the equations. -/
  dual : ∀ i l, D i * functionGerms j h l -
    functionGerms j h l * D i = if i = l then 1 else 0
  /-- The equations are locally nilpotent on the stalk. -/
  torsion : ∀ (t : (transferBimoduleLeft j).RightStalk z) l, ∃ p : ℕ,
    (transferBimoduleLeft j).leftSMul hz (functionGerms j h l ^ p) t = 0
  /-- Their common kernel is spanned by the germ of the generator. -/
  spans : ∀ t, (∀ l, (transferBimoduleLeft j).leftSMul hz (functionGerms j h l) t = 0) →
    ∃ q : ringStalk (differentialOperatorSheaf Z).obj
        ((𝟙 Z.left.toTopCat : Z.left.toTopCat ⟶ Z.left.toTopCat) z),
      MulOpposite.op q • (transferBimoduleLeft j).rightGerm (j.left ⁻¹ᵁ U) z hz e = t
  /-- The germ of the generator is free. -/
  free : ∀ q : ringStalk (differentialOperatorSheaf Z).obj
      ((𝟙 Z.left.toTopCat : Z.left.toTopCat ⟶ Z.left.toTopCat) z),
    MulOpposite.op q • (transferBimoduleLeft j).rightGerm (j.left ⁻¹ᵁ U) z hz e = 0 → q = 0

/-- The rationals in the sections of `j⁻¹D_X`. -/
def ratGerms (U : X.left.Opens) :
    ℚ →+* (inverseImageRing j.left.base (differentialOperatorSheaf X).obj).obj.obj
      (op (j.left ⁻¹ᵁ U)) :=
  (preimageGerms j (le_refl (j.left ⁻¹ᵁ U))).comp
    ((mulOn X U).comp ((algebraMap k Γ(X.left, U)).comp (algebraMap ℚ k)))

variable [IsClosedImmersion j.left]

/-- **Every point has a presentation by equations.** -/
theorem exists_isEquationPresentation (z : Z.left) :
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (hz : z ∈ j.left ⁻¹ᵁ U) (d : ℕ)
      (h : Fin d → Γ(X.left, U)) (e : (transferBimoduleLeft j).carrier.obj (op (j.left ⁻¹ᵁ U)))
      (D : Fin d → (inverseImageRing j.left.base (differentialOperatorSheaf X).obj).obj.obj
        (op (j.left ⁻¹ᵁ U))), IsEquationPresentation j hz h e D := by
  obtain ⟨U, hU, hxU, hb, hc⟩ :=
    exists_adapted_affineOpen j le_rfl (subset_coborder ⟨z, rfl⟩ : j.left z ∈ j.left.coborderRange)
  have hz : z ∈ j.left ⁻¹ᵁ U := hxU
  rcases hc with hbot | ⟨-, -, r, d, c, hker⟩
  · rw [hbot] at hz
    exact hz.elim
  obtain ⟨e, he⟩ := exists_generatesAlong_transferBimoduleLeft j hU hb c hker
  refine ⟨U, hU, hz, d, fun l => c.coord (.inr l), e, normalDerivationGerms j hU c,
    { notMem_basicOpen := fun l w hw hwl => ?_
      exists_mem_basicOpen := fun x hx hxZ => ?_
      isLocallyRightRegular_functionGerms := isLocallyRightRegular_pullSections _ _
        (isLocallyRightRegular_mulOn_coord hU c)
      isPresentedBy := he.isPresentedBy
      commute := fun i l => ((differentialFrameOn X hU (c.reindex finSumFinEquiv)).op_commute
        _ _).map (preimageGerms j (le_refl (j.left ⁻¹ᵁ U)))
      dual := normalDerivationGerms_mul_equationGerms j hU c
      torsion := he.torsion j hz
      spans := he.spans j hz
      free := he.free j hz }⟩
  · have h0 : preimageSections j U (c.coord (.inr l)) = 0 := by
      rw [← RingHom.mem_ker, hker]
      exact Ideal.subset_span ⟨l, rfl⟩
    have hw' : w ∈ Z.left.basicOpen (preimageSections j U (c.coord (.inr l))) := by
      rw [preimageSections_apply, ← Scheme.preimage_basicOpen]
      exact hwl
    rw [h0, Scheme.basicOpen_zero] at hw'
    exact hw'.elim
  · by_contra! hne
    obtain ⟨s, hsO, hxs⟩ := hU.exists_basicOpen_le
      (V := ⟨(Set.range j.left)ᶜ, j.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩)
      ⟨x, hxZ⟩ hx
    have hs : preimageSections j U s = 0 := by
      have : IsReduced Z.left := isReduced_of_smooth Z.hom
      refine (basicOpen_eq_bot_iff _).1 (eq_bot_iff.2 fun w hw => ?_)
      rw [preimageSections_apply, ← Scheme.preimage_basicOpen] at hw
      exact (hsO hw ⟨w, rfl⟩).elim
    rw [← RingHom.mem_ker, hker] at hs
    have hzl : x ∈ X.left.zeroLocus
        (Ideal.span (Set.range fun l => c.coord (.inr l)) : Set Γ(X.left, U)) := by
      rw [Scheme.zeroLocus_span]
      exact (X.left.mem_zeroLocus_iff _ _).2 fun f ⟨l, hl⟩ => hl ▸ hne l
    exact (X.left.mem_zeroLocus_iff _ _).1 hzl s hs hxs

variable {j}

omit [IsClosedImmersion j.left] [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
/-- The presenting sections commute. -/
theorem commute_functionGerms {U : X.left.Opens} {d : ℕ} (h : Fin d → Γ(X.left, U))
    (i l : Fin d) :
    Commute (functionGerms j h i) (functionGerms j h l) :=
  ((Commute.all (h i) (h l)).map (mulOn X U)).map (preimageGerms j (le_refl (j.left ⁻¹ᵁ U)))

variable (j)

/-- **The data of Kashiwara's equivalence near every point.** -/
theorem exists_isKashiwaraAt_transferBimoduleLeft (z : Z.left) :
    ∃ (d : ℕ) (U : Z.left.Opens) (hz : z ∈ U)
      (e : (transferBimoduleLeft j).carrier.obj (op U))
      (a : Fin d → (inverseImageRing j.left.base (differentialOperatorSheaf X).obj).obj.obj
        (op U)),
      IsPresentedBy (transferBimoduleLeft j) e a ∧ (∀ i l, Commute (a i) (a l)) ∧
        IsLocallyRightRegular _ a ∧ ∃ (_ : Module ℚ ((transferBimoduleLeft j).RightStalk z))
          (W : WeylAction ℚ d ((transferBimoduleLeft j).RightStalk z)),
          IsKashiwaraAt (transferBimoduleLeft j) e a hz W := by
  obtain ⟨U, -, hz, d, h, e, D, hP⟩ := exists_isEquationPresentation j z
  exact ⟨d, _, hz, e, _, hP.isPresentedBy, commute_functionGerms h,
    hP.isLocallyRightRegular_functionGerms,
    exists_isKashiwaraAt (transferBimoduleLeft j) hz hP.isPresentedBy (ratGerms j U) D
      (commute_functionGerms h) hP.commute hP.dual hP.torsion hP.spans hP.free⟩

/-- **`D_{X←Z}` is flat from the right on stalks.** -/
theorem isStalkFlat_transferBimoduleLeft_of_isClosedImmersion :
    (transferBimoduleLeft j).IsStalkFlat := fun z N N' g hg => by
  obtain ⟨d, U, hz, e, a, -, -, -, _, W, hW⟩ := exists_isKashiwaraAt_transferBimoduleLeft j z
  exact W.injective_mapRight N hW.X_smul hW.D_smul hW.torsion hW.killed hW.spans hW.free
    g.hom.toAddMonoidHom hg (((transferBimoduleLeft j).stalkTensor z).map g).hom fun _ _ => rfl

omit [CharZero k] in
/-- An operator acting locally nilpotently on the left factor does so on a tensor product. -/
theorem exists_mapLeft_pow_eq_zero {A : Type u} [Ring A] {P : Type u} [AddCommGroup P]
    [Module Aᵐᵒᵖ P] (N : Type u) [AddCommGroup N] [Module A N] (φ : Module.End Aᵐᵒᵖ P)
    (hφ : ∀ t, ∃ p : ℕ, (φ ^ p) t = 0) (y : BalancedTensorProduct A P N) :
    ∃ p : ℕ, BalancedTensorProduct.mapLeft N (φ ^ p) y = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | tmul t n =>
    obtain ⟨p, hp⟩ := hφ t
    refine ⟨p, (BalancedTensorProduct.mapLeft_tmul (φ ^ p) t n).trans ?_⟩
    rw [hp]
    exact DFunLike.congr_fun ((BalancedTensorProduct.tmulHom A P N).map_zero) n
  | add y y' hy hy' =>
    obtain ⟨p, hp⟩ := hy
    obtain ⟨q, hq⟩ := hy'
    refine ⟨p + q, ?_⟩
    rw [map_add, map_add]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · rw [add_comm p, pow_add, map_mul]
      exact (congrArg _ hp).trans (map_zero _)
    · rw [pow_add, map_mul]
      exact (congrArg _ hq).trans (map_zero _)

/-- **Tensor products with `D_{X←Z}` are killed by powers of the equations.** -/
theorem isAnnihilated_sheafTensor_transferBimoduleLeft
    (N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    IsAnnihilated ((transferBimoduleLeft j).sheafTensorOnSheaves.obj N) := fun z t => by
  obtain ⟨U, -, hz, d, h, e, D, hP⟩ := exists_isEquationPresentation j z
  let T := transferBimoduleLeft j
  let R := inverseImageRing j.left.base (differentialOperatorSheaf X).obj
  let t' : (SheafOfModules.stalkAb R z).obj (T.sheafTensor.obj N.val) := t
  choose p hp using fun l => exists_mapLeft_pow_eq_zero _ (T.leftSMul hz (functionGerms j h l))
    (fun q => (hP.torsion q l).imp fun p hp => by rw [← map_pow]; exact hp)
    (T.sheafTensorStalkEquiv z N.val t')
  let b : Fin d → differentialOperatorsOn X U := fun l => mulOn X U (h l ^ p l)
  let a := functionGerms j fun l => h l ^ p l
  have ha : ∀ l, a l = functionGerms j h l ^ p l := fun l =>
    (congrArg (preimageGerms j (le_refl (j.left ⁻¹ᵁ U))) (map_pow (mulOn X U) (h l) (p l))).trans
      (map_pow (preimageGerms j (le_refl (j.left ⁻¹ᵁ U))) (mulOn X U (h l)) (p l))
  obtain ⟨W₀, hW₀, hzW₀, s, hs⟩ := exists_germ_le R hz (T.sheafTensor.obj N.val) t'
  have hkill : ∀ l, ∃ W : Z.left.Opens, z ∈ W ∧ ∃ hW : W ≤ W₀,
      (T.sheafTensor.obj N.val).val.presheaf.map (homOfLE hW).op
        (resElts R a hW₀ l • s) = 0 := fun l => by
    have h0 : stalkSMul R a hz (T.sheafTensor.obj N.val) l t' = 0 := by
      refine (T.sheafTensorStalkEquiv z N.val).injective ?_
      rw [map_zero, T.sheafTensorStalkEquiv_stalkSMul, ha, map_pow]
      exact hp l
    rw [← hs, stalkSMul_germ R a hz _ l hW₀ hzW₀] at h0
    obtain ⟨W, hzW, i, i', hW⟩ := TopCat.Presheaf.germ_eq (T.sheafTensor.obj N.val).val.presheaf
      (U := W₀) (V := W₀) z hzW₀ hzW₀ _ 0 (h0.trans (map_zero _).symm)
    exact ⟨W, hzW, i.le, hW.trans (map_zero _)⟩
  choose W hzW hWle hW using hkill
  let W₁ : Z.left.Opens := W₀ ⊓ Finset.univ.inf W
  have hinf : ∀ S : Finset (Fin d), z ∈ S.inf W := fun S => by
    induction S using Finset.induction_on with
    | empty => exact trivial
    | insert l S _ ih => rw [Finset.inf_insert]; exact ⟨hzW l, ih⟩
  have h₁ : W₁ ≤ W₀ := inf_le_left
  refine ⟨W₁, U, h₁.trans hW₀, ⟨hzW₀, hinf _⟩,
    (T.sheafTensor.obj N.val).val.presheaf.map (homOfLE h₁).op s, d, b,
    (TopCat.Presheaf.germ_res_apply (T.sheafTensor.obj N.val).val.presheaf (homOfLE h₁) z
      ⟨hzW₀, hinf _⟩ s).trans hs, fun l => ?_, fun x hx hxZ => ?_⟩
  · have hle : W₁ ≤ W l := inf_le_right.trans (Finset.inf_le (Finset.mem_univ l))
    have e := congrArg ((T.sheafTensor.obj N.val).val.presheaf.map (homOfLE hle).op) (hW l)
    rw [map_zero] at e
    refine Eq.trans ?_ e
    refine Eq.trans ?_ (ConcreteCategory.congr_hom ((T.sheafTensor.obj N.val).val.presheaf.map_comp
      (homOfLE (hWle l)).op (homOfLE hle).op) _)
    refine Eq.trans ?_ (sectRes_smul (T.sheafTensor.obj N.val) h₁ (resElts R a hW₀ l) s).symm
    exact congrArg (· • _) (resRing_resRing R hW₀ h₁ (a l)).symm
  · obtain ⟨l, hl⟩ := hP.exists_mem_basicOpen x hx hxZ
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨l, rfl⟩) ?_
    have hu : IsUnit (restrictOperators X (X.left.basicOpen_le (h l)) (b l)) := by
      rw [restrictOperators_mulOn, map_pow (restrictSections X (X.left.basicOpen_le (h l)))]
      exact ((X.left.toRingedSpace.isUnit_res_basicOpen (h l)).pow (p l)).map (mulOn X _)
    have hu' := hu.map (germHom (differentialOperatorSheaf X).obj x hl)
    exact (congrArg IsUnit (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf X).obj
      (homOfLE (X.left.basicOpen_le (h l))) x hl (b l))).mp hu'

end

section

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom]

/-- The coordinates cutting out a subspace are regular on the germs of operators. -/
theorem isStalkRegular_mulOn_coord {U : X.left.Opens} (hU : IsAffineOpen U) {r d : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)) {x : X.left} (hx : x ∈ U) :
    IsStalkRegular (differentialOperatorSheaf X) (fun l => mulOn X U (c.coord (.inr l))) hx
      (SheafOfModules.unit (differentialOperatorSheaf X)) :=
  isStalkRegular_of_isLeftRegular _ _ hx _ fun W hxW => by
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    refine ⟨X.left.basicOpen g, hgW, X.left.basicOpen_le g, hxg, ?_⟩
    let := restrictionAlgebra X (X.left.basicOpen_le g)
    have := isScalarTower_restriction X (X.left.basicOpen_le g)
    have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
      hU.isLocalization_basicOpen g
    let c' := c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)
    let : Algebra ℚ Γ(X.left, X.left.basicOpen g) :=
      ((algebraMap k Γ(X.left, X.left.basicOpen g)).comp (algebraMap ℚ k)).toAlgebra
    have : IsNoetherianRing Γ(X.left, X.left.basicOpen g) :=
      isNoetherianRing_sections (X := X) (hU.basicOpen g)
    let R := differentialOperatorSheaf X
    let b : Fin d → R.obj.obj (op U) := fun l => mulOn X U (c.coord (.inr l))
    have h : resElts R b (X.left.basicOpen_le g) =
        fun l => (differentialFrameOn X (hU.basicOpen g) (c'.reindex finSumFinEquiv)).coeff
          (c'.coord (.inr l)) :=
      funext fun l => (restrictOperators_mulOn (X.left.basicOpen_le g) (c.coord (.inr l))).trans
        (coe_differentialFrameOn_coeff X (hU.basicOpen g) _ _).symm
    rw [h]
    exact RightQuotient.isLeftRegular_coeff
      (differentialFrameOn X (hU.basicOpen g) (c'.reindex finSumFinEquiv))
      (fun l => c'.coord (.inr l)) c'.slice.isRightRegular_coord

variable [Smooth Z.hom] (j : Z ⟶ X) [IsClosedImmersion j.left]

/-- **`D_{X←Z}` is presented by pullbacks on each part of constant dimensions.** -/
theorem isPresentedByPullbacks_transferBimoduleLeft (p : ℕ × ℕ) :
    IsPresentedByPullbacks (transferBimoduleLeft j) (dimensionPairLocus j p) (p.2 - p.1) := by
  intro z hz
  obtain ⟨U, hU, hxU, hb, hc⟩ :=
    exists_adapted_affineOpen j le_rfl (subset_coborder ⟨z, rfl⟩ : j.left z ∈ j.left.coborderRange)
  have hzU : z ∈ j.left ⁻¹ᵁ U := hxU
  rcases hc with hbot | ⟨hV, hπ, r, d, c, hker⟩
  · rw [hbot] at hzU
    exact hzU.elim
  obtain ⟨c', -⟩ := exists_coordinateSystem_deriv j c hπ hker
  have := smooth_sections (X := X) hU
  have := smooth_sections (X := Z) hV
  have hX := le_dimensionLocus_of_coordinateSystem hU (c.reindex finSumFinEquiv) hxU
  have hZ := le_dimensionLocus_of_coordinateSystem hV c' hzU
  obtain rfl : p.1 = r := by_contra fun h => ((pairwise_disjoint_dimensionLocus Z h).le
    (show z ∈ dimensionLocus Z p.1 ⊓ dimensionLocus Z r from ⟨hz.1, hZ⟩)).elim
  have h₂ : p.2 = p.1 + d := by_contra fun h => ((pairwise_disjoint_dimensionLocus X h).le
    (show j.left z ∈ dimensionLocus X p.2 ⊓ dimensionLocus X (p.1 + d) from ⟨hz.2, hX⟩)).elim
  obtain rfl : d = p.2 - p.1 := by omega
  obtain ⟨e, he⟩ := exists_generatesAlong_transferBimoduleLeft j hU hb c hker
  exact ⟨_, hzU, e, U, le_rfl, fun l => mulOn X U (c.coord (.inr l)), he.isPresentedBy,
    fun _ _ => (Commute.all _ _).map (mulOn X U), isLocallyRightRegular_mulOn_coord hU c,
    isStalkRegular_mulOn_coord hU c hxU⟩

/-- **`D_{X←Z}` is near every point in the situation of Kashiwara's unit.** -/
theorem isKashiwaraNear_transferBimoduleLeft : IsKashiwaraNear (transferBimoduleLeft j) := fun z =>
  let ⟨d, U, hz, e, a, h⟩ := exists_isKashiwaraAt_transferBimoduleLeft j z
  ⟨d, U, hz, e, a, h⟩

end

end SatakeTheory.ClosedImmersion

end
