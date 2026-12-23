import Canon.Lemmas.MainEquivalence.Uniformisation.DualShift
import Canon.Lemmas.MainEquivalence.Uniformisation.MovingCover
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.CoordinateFunctions

/-!
# The disc at a point near a rational point

In an affine open with a coordinate a moving point of a curve has a disc with the functions of power
series.  At a constant point this is the disc of the uniformiser given by the coordinate, and at a
point that moves to first order it is this disc after the change of the coordinate `t ↦ t + ε c`:
a map from the functions on the open is known from the value of the coordinate and the map up to
an ideal with square zero, or up to `t`.

## Main results

* `SatakeTheory.IsCoordinate.ringHom_ext`, `SatakeTheory.IsCoordinate.powerSeries_ext`: maps from the
  functions on an open with a coordinate.
* `SatakeTheory.MainEquivalence.movingι_toUnit`: constant points.
* `SatakeTheory.MainEquivalence.movingι_eq_discShift`: points that move to first order.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  ClassicalLanglands.CurveBridge HopfAlgebra LanglandsStatement LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (testHom_id)
open SatakeTheory.OpenWindow
open scoped PowerSeries

namespace SatakeTheory

section Ring

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {V : X.Opens} {s : Γ(X, V)}

/-- Maps from the functions on an open with a coordinate are determined by the value of the
coordinate up to an ideal with square zero. -/
theorem IsCoordinate.ringHom_ext (hs : IsCoordinate f s) {B C : Type*} [CommRing B] [CommRing C]
    {φ ψ : Γ(X, V) →+* B} (hk : ∀ c, φ (constants f V c) = ψ (constants f V c)) (h₀ : φ s = ψ s)
    (π : B →+* C) (hπ : ∀ b b', π b = 0 → π b' = 0 → b * b' = 0) (h : π.comp φ = π.comp ψ) :
    φ = ψ := by
  let _ := Module.compHom B φ
  have hz (a) : π (φ a - ψ a) = 0 := (map_sub π _ _).trans (sub_eq_zero.2 (RingHom.congr_fun h a))
  refine RingHom.ext fun a => sub_eq_zero.1 (hs.eq_zero (M := B)
    (d := φ.toAddMonoidHom - ψ.toAddMonoidHom) (fun a b => ?_) (fun c => sub_eq_zero.2 (hk c))
    (sub_eq_zero.2 h₀) a)
  change φ (a * b) - ψ (a * b) = φ a * (φ b - ψ b) + φ b * (φ a - ψ a)
  rw [map_mul, map_mul]
  linear_combination - hπ _ _ (hz a) (hz b)

/-- Maps to power series are determined by the value of the coordinate and the constant terms. -/
theorem IsCoordinate.powerSeries_ext (hs : IsCoordinate f s) {R : Type*} [CommRing R]
    {φ ψ : Γ(X, V) →+* R⟦X⟧} (hk : ∀ c, φ (constants f V c) = ψ (constants f V c)) (h₀ : φ s = ψ s)
    (h : ∀ a, PowerSeries.constantCoeff (φ a) = PowerSeries.constantCoeff (ψ a)) : φ = ψ := by
  let _ := Module.compHom R ((PowerSeries.constantCoeff (R := R)).comp φ)
  refine RingHom.ext fun a => PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    rcases n.eq_zero_or_pos with rfl | -
    · simpa using h a
    have hc (a) (p : R⟦X⟧) : PowerSeries.coeff n (p * (φ a - ψ a)) =
        PowerSeries.constantCoeff p * PowerSeries.coeff n (φ a - ψ a) := by
      obtain ⟨q, hq⟩ : (PowerSeries.X : R⟦X⟧) ^ n ∣ φ a - ψ a :=
        PowerSeries.X_pow_dvd_iff.2 fun m hm => by rw [map_sub, ih m hm, sub_self]
      rw [hq, mul_left_comm]
      simp [PowerSeries.coeff_X_pow_mul']
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hs.eq_zero (M := R)
      (d := (PowerSeries.coeff (R := R) n).toAddMonoidHom.comp
        (φ.toAddMonoidHom - ψ.toAddMonoidHom)) (fun a b => ?_) (fun c => ?_) ?_ a))
    · change PowerSeries.coeff n (φ (a * b) - ψ (a * b)) =
        PowerSeries.constantCoeff (φ a) * PowerSeries.coeff n (φ b - ψ b) +
          PowerSeries.constantCoeff (φ b) * PowerSeries.coeff n (φ a - ψ a)
      rw [h b, ← hc, ← hc, ← map_add]
      congr 1
      rw [map_mul, map_mul]
      ring
    · exact (congrArg (PowerSeries.coeff n) (sub_eq_zero.2 (hk c))).trans (map_zero _)
    · exact (congrArg (PowerSeries.coeff n) (sub_eq_zero.2 h₀)).trans (map_zero _)

end Ring

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

section Values

variable {R : CommAlgCat.{u} k} {q q' : testScheme R ⟶ X} (hq : ⊤ ≤ q.left ⁻¹ᵁ V)

include hV

/-- Points of an affine open with the same values are equal. -/
theorem eq_of_curveValue (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V) (h : curveValue q hq = curveValue q' hq') :
    q = q' :=
  Over.OverMorphism.ext (by rw [← specMap_curveValue hV hq, h, specMap_curveValue hV hq'])

/-- The values at a point given by a map from the functions on the open. -/
theorem curveValue_eq_of_left {φ : Γ(X.left, V) →+* R}
    (h : q.left = Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec) : curveValue q hq = φ :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective
    ((cancel_mono hV.fromSpec).1 ((specMap_curveValue hV hq).trans h)))

end Values

section Constant

variable {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage y)} (ht : IsUniformizerAt y t)
  (hy : ratPointImage y ∈ V) (A : CommAlgCat.{u} k)

/-- The disc at a rational point as a point of the curve. -/
abbrev constantDiscPoint : testScheme (CommAlgCat.of k (A : Type u)⟦X⟧) ⟶ X :=
  discMapOver ht A ≫ fst X (testScheme A)

variable {A} in
theorem constantDiscPoint_naturality {B : CommAlgCat.{u} k} (f : A ⟶ B) :
    discOverMap f ≫ constantDiscPoint ht A = constantDiscPoint ht B :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst X _) (discOverMap_discMapOver ht f)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_fst _ _))))

/-- The centre of the disc. -/
theorem centre_comp_constantDiscPoint :
    testHom (R := .of k (A : Type u)⟦X⟧) (R' := A) (CommAlgCat.ofHom (PointFibre.centre A)) ≫
      constantDiscPoint ht A = toUnit _ ≫ y :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst X (testScheme A))
    (PointFibre.algHomEquivSpec_constantCoeff_comp_discMapOver ht A)).trans
      ((lift_fst _ _).trans (Over.OverMorphism.ext rfl)))

theorem constantDiscPoint_left : (constantDiscPoint ht A).left =
    Spec.map (CommRingCat.ofHom ((PowerSeries.map (algebraMap k A)).comp
      (ht.expansion.comp (X.left.presheaf.germ V _ hy).hom))) ≫ hV.fromSpec := by
  have h : constantDiscPoint ht A = _ ≫ discMap ht := lift_fst _ _
  refine (congrArg (fun q => q.left) h).trans ?_
  change Spec.map _ ≫ Spec.map _ ≫ X.left.fromSpecStalk (ratPointImage y) = _
  rw [← hV.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  rfl

include hV hy in
theorem le_preimage_constantDiscPoint : ⊤ ≤ (constantDiscPoint ht A).left ⁻¹ᵁ V := by
  let g : Spec (CommRingCat.of (A : Type u)⟦X⟧) ⟶ Spec Γ(X.left, V) := Spec.map (CommRingCat.ofHom
    ((PowerSeries.map (algebraMap k A)).comp (ht.expansion.comp (X.left.presheaf.germ V _ hy).hom)))
  have h : ⊤ ≤ (g ≫ hV.fromSpec) ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]
    exact le_rfl
  exact h.trans_eq (congrArg (· ⁻¹ᵁ V) (constantDiscPoint_left hV ht hy A).symm)

variable {hy A} (hst : X.left.presheaf.germ V _ hy s = t)
  (hd : ⊤ ≤ (constantDiscPoint ht A).left ⁻¹ᵁ V) (h : ⊤ ≤ (toUnit (testScheme A) ≫ y).left ⁻¹ᵁ V)

/-- The values at the centre of the disc. -/
theorem constantCoeff_curveValue_constantDiscPoint (a : Γ(X.left, V)) :
    PowerSeries.constantCoeff (curveValue (constantDiscPoint ht A) hd a) =
      curveValue (toUnit _ ≫ y) h a :=
  map_curveValue (centre_comp_constantDiscPoint ht A) hd h a

include hV hst

/-- The coordinate on the disc. -/
theorem curveValue_constantDiscPoint :
    curveValue (constantDiscPoint ht A) hd s = PowerSeries.X := by
  rw [curveValue_eq_of_left hV hd (constantDiscPoint_left hV ht hy A)]
  change PowerSeries.map _ (ht.expansion (X.left.presheaf.germ V _ hy s)) = _
  rw [hst, ht.expansion_self, PowerSeries.map_X]

include ht in
theorem curveValue_toUnit : curveValue (toUnit _ ≫ y) h s = 0 := by
  rw [← constantCoeff_curveValue_constantDiscPoint ht
    (le_preimage_constantDiscPoint hV ht hy A) h, curveValue_constantDiscPoint hV ht hst,
    PowerSeries.constantCoeff_X]

end Constant

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

section Moving

variable (A : MovingPoint V)

/-- The disc of series at a moving point as a point of the curve. -/
abbrev movingDiscPoint : testScheme (CommAlgCat.of k (A.algebra : Type u)⟦X⟧) ⟶ X :=
  movingι hV hs A ≫ fst X (testScheme A.algebra)

theorem movingDiscPoint_eq : movingDiscPoint hV hs A =
    testHom (CommAlgCat.ofHom (openSeries A.isDiscIn hV hs).toAlgHom) ≫
      discCurvePoint (pointDisc A.point) :=
  Category.assoc _ _ _

theorem le_preimage_movingDiscPoint : ⊤ ≤ (movingDiscPoint hV hs A).left ⁻¹ᵁ V := by
  rw [movingDiscPoint_eq]
  exact fun _ _ => le_preimage_discCurvePoint A.isDiscIn.le_preimage trivial

theorem curveValue_movingDiscPoint (a : Γ(X.left, V)) :
    curveValue (movingDiscPoint hV hs A) (le_preimage_movingDiscPoint hV hs A) a =
      openSeries A.isDiscIn hV hs (curveValue (discCurvePoint (pointDisc A.point))
        (le_preimage_discCurvePoint A.isDiscIn.le_preimage) a) :=
  (map_curveValue (movingDiscPoint_eq hV hs A).symm _ _ a).symm

/-- The coordinate on the disc. -/
theorem curveValue_movingDiscPoint_coordinate :
    curveValue (movingDiscPoint hV hs A) (le_preimage_movingDiscPoint hV hs A) s =
      PowerSeries.X + PowerSeries.C (curveValue A.point A.le_preimage s) := by
  have h (q : testScheme A.algebra ⟶ X) (e : A.point = q) (hq : ⊤ ≤ q.left ⁻¹ᵁ V) :
      curveValue q hq s = curveValue A.point A.le_preimage s := by
    subst e
    rfl
  have h' := openSeries_openCoordinate A.isDiscIn hV hs
  rw [openCoordinate, map_sub, openSeries_baseHom, sub_eq_iff_eq_add,
    h _ (A.isDiscIn.eq_point (Finset.mem_singleton_self _))] at h'
  exact (curveValue_movingDiscPoint hV hs A s).trans h'

/-- The values at the centre of the disc. -/
theorem constantCoeff_curveValue_movingDiscPoint (a : Γ(X.left, V)) :
    PowerSeries.constantCoeff
      (curveValue (movingDiscPoint hV hs A) (le_preimage_movingDiscPoint hV hs A) a) =
        curveValue A.point A.le_preimage a := by
  have h := curveValue_sub_mem (D := pointDisc A.point) (Finset.card_singleton _)
    (Finset.mem_singleton_self _) hV A.le_preimage
    (le_preimage_discCurvePoint A.isDiscIn.le_preimage) a
  rw [span_openCoordinate A.isDiscIn hV hs] at h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 h
  have h' := congrArg (openSeries A.isDiscIn hV hs) hb
  rw [map_sub, map_mul, openSeries_openCoordinate, openSeries_baseHom, sub_eq_iff_eq_add] at h'
  rw [curveValue_movingDiscPoint, h', map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul,
    zero_add, PowerSeries.constantCoeff_C]

/-- The parameters on the disc. -/
theorem movingι_snd_left : (movingι hV hs A ≫ snd X (testScheme A.algebra)).left =
    Spec.map (CommRingCat.ofHom (algebraMap A.algebra (A.algebra : Type u)⟦X⟧)) := by
  obtain ⟨i, hi, e⟩ := exists_eq_toDisc_comp (isDiscToCurve_pointDiscι A.point)
  have h : (pointDiscι A.point ≫ snd X (testScheme A.algebra)).left =
      Spec.map (CommRingCat.ofHom (pointDisc A.point).baseHom) := by
    rw [e, testHom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc,
      baseHom_eq hi, Over.comp_left, toDisc_left_eq]
    exact (congrArg (_ ≫ ·) (SpecMap_discParamMap i).symm).trans (Spec.map_comp _ _).symm
  rw [movingι, Category.assoc, Over.comp_left, h]
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c => openSeries_baseHom A.isDiscIn hV hs c)))

end Moving

variable {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage y)} (ht : IsUniformizerAt y t)
  {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)

include hst

/-- **The disc at a constant point.** -/
theorem movingι_toUnit {A : CommAlgCat.{u} k} (h : ⊤ ≤ (toUnit (testScheme A) ≫ y).left ⁻¹ᵁ V) :
    movingι hV hs ⟨A, toUnit _ ≫ y, h⟩ = discMapOver ht A := by
  have hd := le_preimage_constantDiscPoint hV ht hy A
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine eq_of_curveValue hV (le_preimage_movingDiscPoint hV hs ⟨A, _, h⟩) hd
      (hs.powerSeries_ext (fun c => ?_) ?_ fun a => ?_)
    · exact (curveValue_constants _ _ c).trans (curveValue_constants _ _ c).symm
    · refine (curveValue_movingDiscPoint_coordinate hV hs ⟨A, _, h⟩).trans (Eq.trans ?_
        (curveValue_constantDiscPoint hV ht hst hd).symm)
      rw [curveValue_toUnit hV ht hst, map_zero, add_zero]
    · exact (constantCoeff_curveValue_movingDiscPoint hV hs ⟨A, _, h⟩ a).trans
        (constantCoeff_curveValue_constantDiscPoint ht hd h a).symm
  · have h' : discMapOver ht A ≫ snd X (testScheme A) = _ := lift_snd _ _
    exact Over.OverMorphism.ext ((movingι_snd_left hV hs ⟨A, _, h⟩).trans
      (congrArg (fun q => q.left) h').symm)

/-- **The disc at a point that moves to first order.** -/
theorem movingι_eq_discShift {K : CommAlgCat.{u} k} {x : testScheme (dualNumbers K) ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (h₀ : testHom (ofDualNumbers K) ≫ x = toUnit _ ≫ y) :
    movingι hV hs ⟨dualNumbers K, x, hx⟩ =
      discShift (curveValue x hx s : DualNumber K).snd ≫ discMapOver ht (dualNumbers K) := by
  set c := (curveValue x hx s : DualNumber K).snd with hc
  have hy' : ⊤ ≤ (toUnit (testScheme K) ≫ y).left ⁻¹ᵁ V := by
    rw [← h₀]
    exact fun _ _ => hx trivial
  let A : MovingPoint V := ⟨dualNumbers K, x, hx⟩
  let B : MovingPoint V := ⟨K, _, hy'⟩
  let f : A ⟶ B := ⟨ofDualNumbers K, h₀.symm⟩
  have hflow (p : (DualNumber K)⟦X⟧) :
      flowAlong (PowerSeries.derivationT k (DualNumber K)) (C_inr_mul_self' c) p =
        p + PowerSeries.C (TrivSqZeroExt.inr c) * PowerSeries.derivative (DualNumber K) p :=
    flowAlong_apply _ _ _
  have hd := le_preimage_constantDiscPoint hV ht hy (dualNumbers K)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have hq : ⊤ ≤ (discShift c ≫ constantDiscPoint ht (dualNumbers K)).left ⁻¹ᵁ V :=
      fun _ _ => hd trivial
    refine (eq_of_curveValue hV (le_preimage_movingDiscPoint hV hs A) hq (hs.ringHom_ext
      (fun c => ?_) ?_ (PowerSeries.map (TrivSqZeroExt.fstHom k K K).toRingHom)
        (fun p q hp hq => ?_) ?_)).trans (Category.assoc _ _ _).symm
    · exact (curveValue_constants _ _ c).trans (curveValue_constants _ _ c).symm
    · have hs₀ : curveValue x hx s = TrivSqZeroExt.inr c := by
        refine TrivSqZeroExt.ext ?_ ((TrivSqZeroExt.snd_inr _ _).symm.trans (by rw [hc]))
        exact ((map_curveValue h₀ hx hy' s).trans (curveValue_toUnit hV ht hst hy')).trans
          (TrivSqZeroExt.fst_inr K c).symm
      refine (curveValue_movingDiscPoint_coordinate hV hs A).trans (Eq.trans ?_
        (map_curveValue (q := constantDiscPoint ht (dualNumbers K))
          (φ := CommAlgCat.ofHom (flowAlong _ (C_inr_mul_self' c))) rfl hd hq s))
      rw [curveValue_constantDiscPoint hV ht hst]
      refine Eq.trans ?_ (hflow _).symm
      rw [PowerSeries.derivative_X, mul_one]
      exact congrArg (fun r => PowerSeries.X + PowerSeries.C r) hs₀
    · have hz (r : (DualNumber K)⟦X⟧)
          (h : PowerSeries.map (TrivSqZeroExt.fstHom k K K).toRingHom r = 0) (n : ℕ) :
          (PowerSeries.coeff n r).fst = 0 :=
        (PowerSeries.coeff_map _ _ _).symm.trans (congrArg (PowerSeries.coeff n) h)
      refine PowerSeries.ext fun n => (PowerSeries.coeff_mul _ _ _).trans
        (Finset.sum_eq_zero fun i _ => TrivSqZeroExt.ext ?_ ?_)
      · rw [TrivSqZeroExt.fst_mul, hz p hp, zero_mul, TrivSqZeroExt.fst_zero]
      · rw [TrivSqZeroExt.snd_mul, hz p hp, hz q hq, MulOpposite.op_zero, zero_smul, zero_smul,
          add_zero, TrivSqZeroExt.snd_zero]
    · have h₁ : discOverMap (ofDualNumbers K) ≫ movingDiscPoint hV hs A =
          constantDiscPoint ht K := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst X _)
          (movingι_naturality hV hs f)).trans ((Category.assoc _ _ _).trans ?_))
        exact (congrArg (_ ≫ ·) (whiskerLeft_fst _ _)).trans
          (congrArg (· ≫ fst X (testScheme K)) (movingι_toUnit hV hs ht hst hy'))
      have hr : discOverMap (ofDualNumbers K) ≫ discShift c = discOverMap (ofDualNumbers K) := by
        refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext
          fun p => (congrArg (PowerSeries.mapAlgHom (ofDualNumbers K).hom) (hflow p)).trans ?_))
        rw [map_add, map_mul]
        exact add_eq_left.2 (mul_eq_zero_of_left ((PowerSeries.map_C _ _).trans (map_zero _)) _)
      have h₂ : discOverMap (ofDualNumbers K) ≫ discShift c ≫
          constantDiscPoint ht (dualNumbers K) = constantDiscPoint ht K :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans
          (constantDiscPoint_naturality ht (ofDualNumbers K)))
      have hK := le_preimage_constantDiscPoint hV ht hy K
      let ρ := CommAlgCat.ofHom (PowerSeries.mapAlgHom (ofDualNumbers K).hom)
      exact RingHom.ext fun a => (map_curveValue (φ := ρ) h₁
        (le_preimage_movingDiscPoint hV hs A) hK a).trans
          (map_curveValue (φ := ρ) h₂ hq hK a).symm
  · have h₁ : discMapOver ht (dualNumbers K) ≫ snd X (testScheme (dualNumbers K)) = _ :=
      lift_snd _ _
    refine Over.OverMorphism.ext ((movingι_snd_left hV hs A).trans (Eq.symm ?_))
    refine (congrArg (fun q => q.left)
      ((Category.assoc _ _ _).trans (congrArg (discShift c ≫ ·) h₁))).trans ?_
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun a => (hflow (PowerSeries.C a)).trans ?_)))
    rw [PowerSeries.derivative_C, mul_zero, add_zero]
    rfl

end MainEquivalence

end SatakeTheory

end
