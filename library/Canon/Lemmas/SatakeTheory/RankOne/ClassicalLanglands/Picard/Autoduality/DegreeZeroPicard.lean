import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassMul
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DegreeZeroPullback
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.FibreDegree

/-!
# Bundles with fibres in `Pic⁰` pull back to degree zero

Let `u` be a class on `X × J` through which every class of degree zero on the curve over a field
is induced, and `Λ` a class on `J` whose pairing is additive and is `u` along the curve. For a
family of line bundles on `J` with fibres in `Pic⁰` a field-valued fibre differs from a value of
the pairing by an additive class which along the curve is a multiple of the point; the multiple is
zero, so the inverse image along the curve has degree zero on every fibre.

## Main results

* `AlgebraicGeometry.Autoduality.exists_point_of_hasLineDegree_zero`.
* `AlgebraicGeometry.Autoduality.hasFibreDegree_pullback_zero`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open ClassicalLanglands.Picard
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Autoduality
open _root_.AlgebraicGeometry.Scheme Scheme.LineClass _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X J : Over (Spec (CommRingCat.of k))}

/-- A line bundle in `Pic⁰` is additive in the point. -/
theorem along_lift_mul_of_isPicZero [GrpObj J] {T : Over (Spec (CommRingCat.of k))}
    {L : (J ⊗ T).left.Modules} (hL : L.IsInvertible) (h : IsPicZero J L)
    {S : Over (Spec (CommRingCat.of k))} (a b : S ⟶ J) (t : S ⟶ T) :
    along (lift (a * b) t) (LineClass.mk L hL) =
      along (lift a t) (LineClass.mk L hL) * along (lift b t) (LineClass.mk L hL) := by
  have hcl : along (μ[J] ▷ T) (LineClass.mk L hL) =
      along (fst J J ▷ T) (LineClass.mk L hL) * along (snd J J ▷ T) (LineClass.mk L hL) :=
    mk_eq_mk_iff.2 h.2
  have key := congrArg (along (lift (lift a b) t)) hcl
  rw [along_mul, along_along, along_along, along_along] at key
  have e : ∀ φ : J ⊗ J ⟶ J, lift (lift a b) t ≫ (φ ▷ T) = lift (lift a b ≫ φ) t := fun φ ↦ by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rwa [e, e, e, lift_fst, lift_snd] at key

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- The degree on classes of line bundles on the curve over a field. -/
def degreeHom (K : Type u) [Field K] [Algebra k K] :
    (X ⊗ specOver k K).left.LineClass →* Multiplicative ℤ where
  toFun := Quotient.lift
    (fun L ↦ Multiplicative.ofAdd
      ((C.bundleClass L).euler - (1 : C.toTwoChartCurve.BundleClass K).euler))
    fun L L' h ↦ by rw [(C.bundleClass_eq_iff L L').2 h]
  map_one' := by
    change Multiplicative.ofAdd _ = _
    rw [C.bundleClass_unit, sub_self]
    rfl
  map_mul' a b := by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    obtain ⟨L', hL', rfl⟩ := mk_surjective b
    refine congrArg Multiplicative.ofAdd
      (?_ : _ = ((C.bundleClass ⟨L, hL⟩).euler - _) + ((C.bundleClass ⟨L', hL'⟩).euler - _))
    rw [C.bundleClass_tensorObj ⟨L, hL⟩ ⟨L', hL'⟩, TwoChartCurve.BundleClass.euler_mul]
    omega

/-- The degree of the class of a line bundle. -/
theorem degreeHom_mk {K : Type u} [Field K] [Algebra k K] {L : (X ⊗ specOver k K).left.Modules}
    (hL : L.IsInvertible) :
    degreeHom C K (LineClass.mk L hL) = Multiplicative.ofAdd
      ((C.bundleClass ⟨L, hL⟩).euler - (1 : C.toTwoChartCurve.BundleClass K).euler) :=
  rfl

/-- The degree of a class is zero exactly when the bundle has degree zero. -/
theorem degreeHom_eq_one_iff {K : Type u} [Field K] [Algebra k K]
    {L : (X ⊗ specOver k K).left.Modules} (hL : L.IsInvertible) :
    degreeHom C K (LineClass.mk L hL) = 1 ↔
      HasLineDegree (snd X (specOver k K)).left L 0 := by
  rw [C.hasLineDegree_iff ⟨L, hL⟩ 0, degreeHom_mk, _root_.add_zero, ofAdd_eq_one, sub_eq_zero]

/-- The ideal of a rational point has degree `-1` after any extension of the field. -/
theorem degreeHom_idealModule {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
    (hI : (idealModule x.left).IsInvertible) (K : Type u) [Field K] [Algebra k K] :
    degreeHom C K (along (fst X (specOver k K)) (LineClass.mk (idealModule x.left) hI)) =
      Multiplicative.ofAdd (-1) := by
  let L₀ : (X ⊗ specOver k k).left.LineBundle :=
    ⟨(Scheme.Modules.pullback (fst X (specOver k k)).left).obj (idealModule x.left), hI.pullback _⟩
  let g : specOver k K ⟶ specOver k k := specOverMap (IsScalarTower.toAlgHom k k K)
  have hg : (X ◁ g) ≫ fst X (specOver k k) = fst X (specOver k K) := whiskerLeft_fst X g
  have hcl : degreeHom C K (along (fst X (specOver k K)) (LineClass.mk (idealModule x.left) hI)) =
      degreeHom C K (LineClass.mk _ (L₀.2.pullback (X ◁ g).left)) := by
    rw [← hg, ← along_along]
    rfl
  have hclass : C.bundleClass ⟨_, L₀.2.pullback (X ◁ g).left⟩ =
      TwoChartCurve.BundleClass.baseChange K (C.bundleClass L₀) :=
    C.bundleClass_pullback K L₀
  have h₁ : (1 : C.toTwoChartCurve.BundleClass K).euler =
      (1 : C.toTwoChartCurve.BundleClass k).euler := by
    rw [← map_one (TwoChartCurve.BundleClass.baseChange (C := C.toTwoChartCurve) (R := k) K),
      TwoChartCurve.BundleClass.euler_baseChange]
  rw [hcl, degreeHom_mk, hclass, TwoChartCurve.BundleClass.euler_baseChange, h₁]
  -- over `k` the class is inverse to the class of the point
  let y : specOver k k ⟶ X := toUnit (specOver k k) ≫ x
  let y' : Spec (CommRingCat.of k) ⟶ X.left := x.left
  have hy' : y' ≫ X.hom = 𝟙 _ := Over.w x
  obtain ⟨φ⟩ := DetCohomology.nonempty_fromCurve_idealModule_iso hy' (specOver k k)
  have hsec : DetCohomology.pointSection hy' (specOver k k) = (lift y (𝟙 _)).left :=
    Limits.pullback.hom_ext
      ((DetCohomology.pointSection_fst hy' _).trans
        (congrArg CommaMorphism.left (lift_fst y (𝟙 (specOver k k)))).symm)
      ((DetCohomology.pointSection_snd hy' _).trans
        (congrArg CommaMorphism.left (lift_snd y (𝟙 (specOver k k)))).symm)
  have hpoint : ∀ {U : X.left.Opens}, x.left (IsLocalRing.closedPoint k) ∈ U →
      ⊤ ≤ y.left ⁻¹ᵁ U := fun {U} hU t _ ↦ by
    change x.left ((toUnit (specOver k k)).left t) ∈ U
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [Subsingleton.elim ((toUnit (specOver k k)).left t) (IsLocalRing.closedPoint k)]
    exact hU
  obtain ⟨p, hp⟩ : ∃ p, C.bundleClass L₀ = (TwoChartCurve.BundleClass.ofPoint
      C.toTwoChartCurve p)⁻¹ := by
    rcases TopologicalSpace.Opens.mem_sup.1
      (C.sup_eq_top.ge (TopologicalSpace.Opens.mem_top (x.left (IsLocalRing.closedPoint k))))
      with h | h
    · obtain ⟨hL, he⟩ := C.exists_bundleClass_idealModule₀ (hpoint h)
      exact ⟨_, Eq.trans ((C.bundleClass_eq_iff L₀ ⟨_, hL⟩).2 ⟨φ ≪≫ eqToIso (by rw [hsec])⟩) he⟩
    · obtain ⟨hL, he⟩ := C.exists_bundleClass_idealModule₁ (hpoint h)
      exact ⟨_, Eq.trans ((C.bundleClass_eq_iff L₀ ⟨_, hL⟩).2 ⟨φ ≪≫ eqToIso (by rw [hsec])⟩) he⟩
  have := TwoChartCurve.BundleClass.euler_mul_ofPoint
    (TwoChartCurve.BundleClass.ofPoint C.toTwoChartCurve p)⁻¹ p
  rw [inv_mul_cancel] at this
  rw [hp]
  congr 1
  omega

variable (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

include C in
/-- If `J` represents `Pic⁰` with universal bundle `U`, every bundle of degree zero on the curve
over a field is the inverse image of `U` along a point. -/
theorem exists_point_of_hasLineDegree_zero
    (r : (picardDegreeFunctor x 0).RepresentableBy J) (U : RigidifiedLineBundle x J)
    (hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U) (K : Type u) [Field K] [Algebra k K]
    (M : (X ⊗ specOver k K).left.Modules) (hM : M.IsInvertible)
    (hdeg : HasLineDegree (snd X (specOver k K)).left M 0) :
    ∃ b : specOver k K ⟶ J, along (X ◁ b) (LineClass.mk U.bundle.1 U.bundle.2) =
      LineClass.mk M hM := by
  have : Subsingleton (specOver k K).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨τ⟩ := mk_eq_one_iff.1 (eq_one_of_subsingleton
    (LineClass.mk _ (hM.pullback (sectionAlong x (specOver k K)).left)))
  let R : RigidifiedLineBundle x (specOver k K) := ⟨⟨M, hM⟩, τ⟩
  have hR : HasFibreDegree R.bundle.1 0 := (C.hasFibreDegree_iff ⟨M, hM⟩ 0).2 fun K' _ _ _ _ ↦ by
    have h := (C.hasLineDegree_iff ⟨M, hM⟩ 0).1 hdeg
    rw [← map_one (TwoChartCurve.BundleClass.baseChange (C := C.toTwoChartCurve) (R := K) K'),
      TwoChartCurve.BundleClass.euler_baseChange, TwoChartCurve.BundleClass.euler_baseChange]
    exact h
  let e : (picardDegreeFunctor x 0).obj (op (specOver k K)) :=
    ⟨Quotient.mk'' R, R, rfl, hR⟩
  refine ⟨r.homEquiv.symm e, ?_⟩
  have h : (r.homEquiv (r.homEquiv.symm e)).1 = (Quotient.mk'' R : _root_.Quotient _) :=
    congrArg Subtype.val (r.homEquiv.apply_symm_apply e)
  have h' : (rigidifiedPicard x).map (r.homEquiv.symm e).op (r.homEquiv (𝟙 J)).1 =
      (Quotient.mk'' R : _root_.Quotient _) := by
    rw [← h]
    conv_rhs => rw [r.homEquiv_eq]
    rfl
  rw [hU] at h'
  obtain ⟨θ, -⟩ := Quotient.exact' h'
  exact mk_eq_mk_iff.2 ⟨θ⟩

variable [GrpObj J] [IsCommMonObj J] [IsSeparated J.hom] {f : X ⟶ J}
  {P : Over (Spec (CommRingCat.of k))} [IsProper P.hom] {κ : Type*} [Fintype κ]
  (q : κ → (P ⟶ X)) (hq : Surjective (∏ j, q j ≫ f).left)
  {u : (X ⊗ J).left.LineClass} {Λ : J.left.LineClass}
  (hmul : ∀ {S : Over (Spec (CommRingCat.of k))} (a b c : S ⟶ J),
    pairing Λ (a * b) c = pairing Λ a c * pairing Λ b c)
  (hcurve : ∀ {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X) (c : S ⟶ J),
    pairing Λ (y ≫ f) c = along (lift y c) u)
  (hrep : ∀ (K : Type u) [Field K] [Algebra k K] (M : (X ⊗ specOver k K).left.Modules)
    (hM : M.IsInvertible), HasLineDegree (snd X (specOver k K)).left M 0 →
      ∃ b : specOver k K ⟶ J, along (X ◁ b) u = LineClass.mk M hM)

include C x hq hmul hcurve hrep in
/-- A family of line bundles on `J` with fibres in `Pic⁰` pulls back along the curve to a family
of degree zero. -/
theorem hasFibreDegree_pullback_zero {S : Over (Spec (CommRingCat.of k))}
    {L : (J ⊗ S).left.Modules} (hL : L.IsInvertible) (h : HasPicZeroFibres L) :
    HasFibreDegree ((Scheme.Modules.pullback (f ▷ S).left).obj L) 0 := fun K _ b s ↦ by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = b := ⟨_, Spec.map_preimage b⟩
  let := ψ.hom.toAlgebra
  let T : Over (Spec (CommRingCat.of k)) := specOver k K
  let N : (J ⊗ T).left.LineClass := LineClass.mk _ (hL.pullback (J ◁ s).left)
  let y' : Spec (CommRingCat.of k) ⟶ X.left := x.left
  have hI : (idealModule x.left).IsInvertible :=
    DetCohomology.isInvertible_idealModule_point (y := y') (Over.w x)
  let c : (X ⊗ T).left.LineClass := along (fst X T) (LineClass.mk (idealModule x.left) hI)
  let M := (Scheme.Modules.pullback (X ◁ s).left).obj ((Scheme.Modules.pullback (f ▷ S).left).obj L)
  have hM : M.IsInvertible := (hL.pullback _).pullback _
  have hMN : along (f ▷ T) N = LineClass.mk M hM := by
    change along (f ▷ T) (along (J ◁ s) (LineClass.mk L hL)) =
      along (X ◁ s) (along (f ▷ S) (LineClass.mk L hL))
    rw [along_along, along_along, whisker_exchange]
    rfl
  change HasLineDegree (snd X T).left M 0
  rw [← degreeHom_eq_one_iff C hM, ← hMN]
  set e := Multiplicative.toAdd (degreeHom C K (along (f ▷ T) N)) with he
  obtain ⟨M₀, hM₀, hM₀c⟩ := mk_surjective (along (f ▷ T) N * c ^ e)
  have hdeg₀ : HasLineDegree (snd X T).left M₀ 0 := by
    rw [← degreeHom_eq_one_iff C hM₀, hM₀c, map_mul, map_zpow,
      degreeHom_idealModule C hI K, ← ofAdd_zsmul, smul_eq_mul, mul_neg, _root_.mul_one, he,
      ofAdd_neg, ofAdd_toAdd, mul_inv_cancel]
  obtain ⟨b₀, hb₀⟩ := hrep K M₀ hM₀ hdeg₀
  let N' : (J ⊗ T).left.LineClass := pairing Λ (fst J T) (snd J T ≫ b₀) / N
  have hN' : ∀ {R : Over (Spec (CommRingCat.of k))} (a a' : R ⟶ J) (t : R ⟶ T),
      along (lift (a * a') t) N' = along (lift a t) N' * along (lift a' t) N' := fun a a' t ↦ by
    have hval : ∀ a₀ : _ ⟶ J, along (lift a₀ t) N' =
        pairing Λ a₀ (t ≫ b₀) / along (lift a₀ t) N := fun a₀ ↦ by
      rw [along_div, along_pairing, lift_fst, lift_snd_assoc]
    rw [hval, hval, hval, hmul, along_lift_mul_of_isPicZero _ (h K _ s)]
    exact (div_mul_div_comm _ _ _ _).symm
  have hN'f : along (f ▷ T) N' = along (fst X T) (LineClass.mk (idealModule x.left) hI) ^ e := by
    have hpair : along (f ▷ T) (pairing Λ (fst J T) (snd J T ≫ b₀)) = along (X ◁ b₀) u := by
      rw [along_pairing, whiskerRight_fst, whiskerRight_snd_assoc, hcurve]
      congr 1
    rw [along_div, hpair, hb₀, hM₀c, mul_div_cancel_left]
  have h0 := eq_zero_of_along_eq_zpow_pointClass q hq (Iso.refl T.left) (Category.id_comp _)
    (fun a a' t ↦ hN' a a' t) hI e hN'f
  exact toAdd_eq_zero.1 (he.symm.trans h0)

end SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

end
