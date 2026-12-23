import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Tail
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HomotopyInvariance
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineIsometries
import Mathlib.Topology.LocalAtTarget

/-!
# The closure of a braid and isometries of lines

The numbers of the closing strands give isometries from the lines before the first letter to those
after the last letter. Over the space of these isometries, the space of the closed braid is
contractible.
-/

universe w

open scoped lp unitInterval
open CategoryTheory TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson InnerProductSpace

noncomputable section

namespace WebsterWilliamson

theorem continuous_phase : Continuous phase :=
  ((Complex.continuous_ofReal.comp (Units.continuous_val.norm.inv₀ fun c ↦
    norm_ne_zero_iff.2 c.ne_zero)).mul Units.continuous_val).subtype_mk _

theorem phase_mul (a b : ℂˣ) : phase (a * b) = phase a * phase b := by
  refine Circle.ext ?_
  change ((‖((a * b : ℂˣ) : ℂ)‖⁻¹ : ℝ) : ℂ) * ((a * b : ℂˣ) : ℂ) =
    ((‖(a : ℂ)‖⁻¹ : ℝ) : ℂ) * a * (((‖(b : ℂ)‖⁻¹ : ℝ) : ℂ) * b)
  rw [Units.val_mul, norm_mul, mul_inv]
  push_cast
  ring

theorem phase_toUnits (c : Circle) : phase (Circle.toUnits c) = c := by
  refine Circle.ext ?_
  change ((‖(c : ℂ)‖⁻¹ : ℝ) : ℂ) * (c : ℂ) = c
  rw [Circle.norm_coe, inv_one, Complex.ofReal_one, one_mul]

/-- A number is determined by its phase and its absolute value. -/
theorem eq_of_phase_eq {a b : ℂˣ} (h : phase a = phase b) (h' : ‖(a : ℂ)‖ = ‖(b : ℂ)‖) : a = b := by
  have h₁ : ((‖(a : ℂ)‖⁻¹ : ℝ) : ℂ) * a = ((‖(b : ℂ)‖⁻¹ : ℝ) : ℂ) * b := congrArg Subtype.val h
  rw [h'] at h₁
  exact Units.ext (mul_left_cancel₀ (by simp) h₁)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

namespace ClosedCoordinates

instance : ContinuousConstSMul (torus w) (ClosedCoordinates w) where
  continuous_const_smul t := ((continuous_const_smul t).comp continuous_fst).prodMk
    (continuous_pi fun q ↦
      (continuous_const.mul ((continuous_apply q).comp continuous_snd)).div_const _)

/-- The isometry of a closing strand, from the line before the first letter to that after the last
letter. -/
def isometry (y : ClosedCoordinates w) (q : Fin n) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  ((Coordinates.isEquivariant_first w q).direction y.1).isometry
    ((phase (y.2 q))⁻¹ • (Coordinates.isEquivariant_last w q).direction y.1)

theorem isometry_smul (t : torus w) (y : ClosedCoordinates w) (q : Fin n) :
    (t • y).isometry q = y.isometry q := by
  have h : phase (t.1 0 q) * phase ((t • y).2 q) = phase (t.1 (Fin.last _) q) * phase (y.2 q) := by
    rw [← phase_mul, ← phase_mul]
    exact congrArg phase (mul_div_cancel _ _)
  change ((Coordinates.isEquivariant_first w q).direction (t • y.1)).isometry
    ((phase ((t • y).2 q))⁻¹ • (Coordinates.isEquivariant_last w q).direction (t • y.1)) = _
  rw [IsEquivariant.direction_smul, IsEquivariant.direction_smul, UnitVector.isometry_smul_left,
    ← UnitVector.isometry_smul_right, smul_smul, smul_smul, isometry, ← mul_inv, h, mul_inv,
    mul_right_comm, inv_mul_cancel, one_mul]

theorem continuous_isometry (q : Fin n) :
    Continuous fun y : ClosedCoordinates w ↦ y.isometry q :=
  continuous_rankOne
    (UnitVector.continuous_val.comp
      ((continuous_phase.comp ((continuous_apply q).comp continuous_snd)).inv.smul
        ((Coordinates.isEquivariant_last w q).direction.continuous.comp continuous_fst)))
    (UnitVector.continuous_val.comp
      ((Coordinates.isEquivariant_first w q).direction.continuous.comp continuous_fst))

/-- The absolute value of the number of a closing strand, compared with the lengths of the vectors
at its ends. -/
def size (y : ClosedCoordinates w) (q : Fin n) : ℝ :=
  ‖(y.2 q : ℂ)‖ * ‖y.1.first q‖ / ‖(y.1.2 q).1‖

theorem size_pos (y : ClosedCoordinates w) (q : Fin n) : 0 < y.size q :=
  div_pos (mul_pos (norm_pos_iff.2 (y.2 q).ne_zero) (norm_pos_iff.2 (y.1.first_ne_zero q)))
    (norm_pos_iff.2 (y.1.2 q).2)

theorem size_smul (t : torus w) (y : ClosedCoordinates w) (q : Fin n) :
    (t • y).size q = y.size q := by
  have h₀ := norm_ne_zero_iff.2 (t.1 0 q).ne_zero
  have h₁ := norm_ne_zero_iff.2 (t.1 (Fin.last _) q).ne_zero
  change ‖((t.1 (Fin.last _) q * y.2 q / t.1 0 q : ℂˣ) : ℂ)‖ * ‖(t • y.1).first q‖ /
    ‖(t.1 (Fin.last _) q : ℂ) • (y.1.2 q).1‖ = _
  rw [Coordinates.first_smul, norm_smul, norm_smul, Units.val_div_eq_div_val, Units.val_mul,
    norm_div, norm_mul, size]
  field_simp

theorem continuous_size (q : Fin n) : Continuous fun y : ClosedCoordinates w ↦ y.size q :=
  (((Units.continuous_val.comp ((continuous_apply q).comp continuous_snd)).norm).mul
    ((Coordinates.continuous_first q).comp continuous_fst).norm).div
      ((Coordinates.continuous_vector q).comp continuous_fst).norm
        fun y ↦ norm_ne_zero_iff.2 (y.1.2 q).2

/-- The numbers of the closing strands are determined by the isometries and absolute values. -/
theorem ext {y y' : ClosedCoordinates w} (h : y.1 = y'.1) (hi : y.isometry = y'.isometry)
    (hs : y.size = y'.size) : y = y' := by
  obtain ⟨x, z⟩ := y
  obtain ⟨x', z'⟩ := y'
  obtain rfl : x = x' := h
  refine Prod.ext rfl (funext fun q ↦ eq_of_phase_eq ?_ ?_)
  · let v := (Coordinates.isEquivariant_last w q).direction x
    have h₁ := DFunLike.congr_fun (congrFun hi q)
      ((Coordinates.isEquivariant_first w q).direction x).1
    have h₂ : (phase (z q))⁻¹ • v = (phase (z' q))⁻¹ • v :=
      Subtype.ext ((UnitVector.isometry_apply _ _).symm.trans
        (h₁.trans (UnitVector.isometry_apply _ _)))
    refine (mul_inv_eq_one.1 (UnitVector.eq_one_of_smul_eq (ξ := v) ?_)).symm
    rw [mul_smul, h₂, smul_inv_smul]
  · refine mul_right_cancel₀ (norm_ne_zero_iff.2 (x.first_ne_zero q)) ?_
    exact (div_left_inj' (norm_ne_zero_iff.2 (x.2 q).2)).1 (congrFun hs q)

/-- The factor by which the number of a strand is multiplied during the contraction. -/
def factor (y : ClosedCoordinates w) (t : I) (q : Fin n) : ℝ := σ t + t * (y.size q)⁻¹

theorem factor_pos (y : ClosedCoordinates w) (t : I) (q : Fin n) : 0 < y.factor t q := by
  have h := inv_pos.2 (y.size_pos q)
  obtain h' | h' := t.2.1.eq_or_lt
  · have h₁ : ((σ t : I) : ℝ) = 1 := by rw [unitInterval.coe_symm_eq, ← h', sub_zero]
    rw [factor, h₁, ← h', zero_mul, add_zero]
    exact one_pos
  · exact add_pos_of_nonneg_of_pos (σ t).2.1 (mul_pos h' h)

/-- The contraction moves the number of every strand along a ray. -/
def contract (y : ClosedCoordinates w) (t : I) : ClosedCoordinates w :=
  (y.1, fun q ↦ y.2 q * Units.mk0 (y.factor t q : ℂ) (by simpa using (y.factor_pos t q).ne'))

theorem contract_smul (s : torus w) (y : ClosedCoordinates w) (t : I) :
    (s • y).contract t = s • y.contract t := by
  refine Prod.ext rfl (funext fun q ↦ Units.ext ?_)
  have h : (s • y).factor t q = y.factor t q := by rw [factor, size_smul, factor]
  change ((s.1 (Fin.last _) q * y.2 q / s.1 0 q : ℂˣ) : ℂ) * ((s • y).factor t q : ℂ) =
    ((s.1 (Fin.last _) q * (y.2 q * Units.mk0 (y.factor t q : ℂ) _) / s.1 0 q : ℂˣ) : ℂ)
  rw [h, Units.val_div_eq_div_val, Units.val_div_eq_div_val, Units.val_mul, Units.val_mul,
    Units.val_mul, Units.val_mk0]
  ring

theorem continuous_contract : Continuous fun p : ClosedCoordinates w × I ↦ p.1.contract p.2 := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun q ↦
    Units.isEmbedding_val₀.continuous_iff.2 ?_)
  have h : Continuous fun p : ClosedCoordinates w × I ↦ p.1.factor p.2 q :=
    (continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_snd).mul
        (((continuous_size q).comp continuous_fst).inv₀ fun p ↦ (p.1.size_pos q).ne'))
  exact (Units.continuous_val.comp ((continuous_apply q).comp
    (continuous_snd.comp continuous_fst))).mul (Complex.continuous_ofReal.comp h)

theorem contract_zero (y : ClosedCoordinates w) : y.contract 0 = y := by
  refine Prod.ext rfl (funext fun q ↦ Units.ext ?_)
  change (y.2 q : ℂ) * ((y.factor 0 q : ℝ) : ℂ) = y.2 q
  simp [factor]

theorem isometry_contract (y : ClosedCoordinates w) (t : I) (q : Fin n) :
    (y.contract t).isometry q = y.isometry q := by
  have h : phase ((y.contract t).2 q) = phase (y.2 q) := by
    refine (phase_mul _ _).trans (mul_eq_left.2 (Circle.ext ?_))
    change ((‖(y.factor t q : ℂ)‖⁻¹ : ℝ) : ℂ) * (y.factor t q : ℂ) = 1
    have h := y.factor_pos t q
    rw [Complex.norm_real, Real.norm_of_nonneg h.le, ← Complex.ofReal_mul, inv_mul_cancel₀ h.ne',
      Complex.ofReal_one]
  rw [isometry, isometry, h]
  rfl

theorem size_contract_one (y : ClosedCoordinates w) (q : Fin n) : (y.contract 1).size q = 1 := by
  have h := y.size_pos q
  change ‖(y.2 q : ℂ) * ((y.factor 1 q : ℝ) : ℂ)‖ * ‖y.1.first q‖ / ‖(y.1.2 q).1‖ = 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (y.factor_pos 1 q).le, mul_right_comm,
    mul_div_right_comm]
  change y.size q * _ = 1
  simp [factor, h.ne']

end ClosedCoordinates

namespace ClosedBraid

/-- The point with given coordinates. -/
def mk : C(ClosedCoordinates w, ClosedBraid w) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : ClosedCoordinates w → ClosedBraid w) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem cut_mk (y : ClosedCoordinates w) : cut (mk y) = OpenBraid.mk y.1 := rfl

theorem mk_smul (t : torus w) (y : ClosedCoordinates w) : mk (t • y) = mk y :=
  Quotient.sound ⟨t, rfl⟩

variable (w) in
/-- The isometries between the lines before the first letter and those after the last one. -/
def isometries :
    C(ClosedBraid w, LineIsometries (OpenBraid.firstLine w) (OpenBraid.lastLine w)) where
  toFun y := ⟨(cut y, fun q ↦ Quotient.lift (fun y : ClosedCoordinates w ↦ y.isometry q) (by
      rintro _ y ⟨t, rfl⟩
      exact y.isometry_smul t q) y), by
    obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
    exact fun q ↦ ⟨_, _, (IsEquivariant.line_mk _ _).symm,
      (UnitVector.line_smul _ _).trans (IsEquivariant.line_mk _ _).symm, rfl⟩⟩
  continuous_toFun := (cut.continuous.prodMk (continuous_pi fun q ↦
    (ClosedCoordinates.continuous_isometry q).quotient_lift _)).subtype_mk _

theorem isometries_mk_eq {y y' : ClosedCoordinates w} (h : y.1 = y'.1)
    (h' : y.isometry = y'.isometry) : isometries w (mk y) = isometries w (mk y') :=
  Subtype.ext (Prod.ext (congrArg OpenBraid.mk h) h')

variable (w) in
theorem base_isometries (y : ClosedBraid w) : LineIsometries.base (isometries w y) = cut y := rfl

/-- The absolute values of the numbers of the closing strands. -/
def size : C(ClosedBraid w, Fin n → ℝ) where
  toFun := Quotient.lift ClosedCoordinates.size (by
    rintro _ y ⟨t, rfl⟩
    exact funext (y.size_smul t))
  continuous_toFun := (continuous_pi ClosedCoordinates.continuous_size).quotient_lift _

/-- A point is determined by its isometries and its absolute values. -/
theorem ext {y y' : ClosedBraid w} (h : isometries w y = isometries w y')
    (h' : y.size = y'.size) : y = y' := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  obtain ⟨y', rfl⟩ := isOpenQuotientMap_mk.surjective y'
  obtain ⟨t, ht⟩ := OpenBraid.mk_eq_mk_iff.1 (congrArg LineIsometries.base h)
  rw [← mk_smul t y] at h h' ⊢
  exact congrArg mk (ClosedCoordinates.ext ht (congrArg (fun z : LineIsometries _ _ ↦ z.1.2) h) h')

instance : T2Space (ClosedBraid w) :=
  .of_injective_continuous (f := fun y ↦ (isometries w y, y.size))
    (fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    ((isometries w).continuous.prodMk size.continuous)

theorem isQuotientMap_isometries : Topology.IsQuotientMap (isometries w) := by
  let S : Set (OpenBraid w × (Fin n → ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))) := {z | ∀ k, ∃ u v : UnitVector,
    u.line = OpenBraid.firstLine w k z.1 ∧ v.line = OpenBraid.lastLine w k z.1 ∧
      z.2 k = u.isometry v}
  let u (q : Fin n) := (Coordinates.isEquivariant_first w q).direction
  let v (q : Fin n) := (Coordinates.isEquivariant_last w q).direction
  have h (p : Prod.map OpenBraid.mk id ⁻¹' S) (q : Fin n) :
      ∃ c : Circle, p.1.2 q = (u q p.1.1).isometry (c • v q p.1.1) := by
    obtain ⟨u', v', hu, hv, h⟩ := p.2 q
    obtain ⟨a, rfl⟩ := (UnitVector.line_eq_iff _ _).1
      ((IsEquivariant.line_mk _ _).symm.trans hu.symm)
    obtain ⟨b, rfl⟩ := (UnitVector.line_eq_iff _ _).1
      ((IsEquivariant.line_mk _ _).symm.trans hv.symm)
    refine ⟨a⁻¹ * b, h.trans ?_⟩
    rw [UnitVector.isometry_smul_left, mul_smul, ← UnitVector.isometry_smul_right]
  choose c hc using h
  have hc' (q : Fin n) : Continuous fun p ↦ c p q := by
    have h (p : Prod.map OpenBraid.mk id ⁻¹' S) :
        (c p q : ℂ) = inner ℂ (v q p.1.1).1 (p.1.2 q (u q p.1.1).1) := by
      rw [hc, UnitVector.isometry_apply, UnitVector.coe_smul, inner_smul_right,
        inner_self_eq_norm_sq_to_K, (v q p.1.1).2, RCLike.ofReal_one, one_pow, mul_one]
    refine continuous_induced_rng.2 ((continuous_congr h).2 ?_)
    have hx : Continuous fun p : Prod.map OpenBraid.mk id ⁻¹' S ↦ p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hT : Continuous fun p : Prod.map OpenBraid.mk id ⁻¹' S ↦ p.1.2 q :=
      (continuous_apply q).comp (continuous_snd.comp continuous_subtype_val)
    exact (UnitVector.continuous_val.comp ((v q).continuous.comp hx)).inner
      (hT.clm_apply (UnitVector.continuous_val.comp ((u q).continuous.comp hx)))
  let f (p : Prod.map OpenBraid.mk id ⁻¹' S) : ClosedBraid w :=
    mk (p.1.1, fun q ↦ Circle.toUnits (c p q)⁻¹)
  have hf : Continuous f := mk.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_pi fun q ↦ Units.isEmbedding_val₀.continuous_iff.2
      (continuous_subtype_val.comp (hc' q).inv)))
  refine .of_comp hf (isometries w).continuous ?_
  have h : isometries w ∘ f = S.restrictPreimage (Prod.map OpenBraid.mk id) :=
    funext fun p ↦ Subtype.ext (Prod.ext rfl (funext fun q ↦ by
      refine Eq.trans ?_ (hc p q).symm
      change (u q p.1.1).isometry ((phase (Circle.toUnits (c p q)⁻¹))⁻¹ • v q p.1.1) = _
      rw [phase_toUnits, inv_inv]))
  rw [h]
  exact ((OpenBraid.isOpenQuotientMap_mk.prodMap .id).restrictPreimage S).isQuotientMap

/-- The contraction of the closing strands. -/
def contract : C(ClosedBraid w × I, ClosedBraid w) where
  toFun p := Quotient.map (fun y : ClosedCoordinates w ↦ y.contract p.2) (by
    rintro _ y ⟨t, rfl⟩
    exact ⟨t, (y.contract_smul t p.2).symm⟩) p.1
  continuous_toFun := (isOpenQuotientMap_mk.prodMap .id).isQuotientMap.continuous_iff.2
    (mk.continuous.comp ClosedCoordinates.continuous_contract)

theorem contract_zero (y : ClosedBraid w) : contract (y, 0) = y := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  exact congrArg mk y.contract_zero

theorem isometries_contract (p : ClosedBraid w × I) :
    isometries w (contract p) = isometries w p.1 := by
  obtain ⟨y, t⟩ := p
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  exact isometries_mk_eq (y := y.contract t) rfl (funext (y.isometry_contract t))

theorem size_contract_one (y : ClosedBraid w) : (contract (y, 1)).size = 1 := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  exact funext y.size_contract_one

/-- The isometries have a section, which is the end of the contraction. -/
theorem exists_section : ∃ s : C(LineIsometries (OpenBraid.firstLine w) (OpenBraid.lastLine w),
    ClosedBraid w), (∀ z, isometries w (s z) = z) ∧ ∀ y, contract (y, 1) = s (isometries w y) := by
  choose r hr using (isQuotientMap_isometries (w := w)).surjective
  have h (y : ClosedBraid w) : contract (y, 1) = contract (r (isometries w y), 1) :=
    ext (by rw [isometries_contract, isometries_contract, hr])
      (by rw [size_contract_one, size_contract_one])
  refine ⟨⟨fun z ↦ contract (r z, 1), isQuotientMap_isometries.continuous_iff.2 ?_⟩, fun z ↦ ?_, h⟩
  · exact (continuous_congr h).1 (contract.continuous.comp (.prodMk_left 1))
  · exact (isometries_contract _).trans (hr z)

variable (w) in
/-- Over the space of isometries, the space of the closed braid is contractible. -/
theorem isIso_unit_isometries (R : Type) [Ring R]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} R) X)] :
    IsIso (directImageAdjunction R (TopCat.ofHom (isometries w))).unit :=
  exists_section.elim fun s h ↦ isIso_unit_of_fibreHomotopy (X := TopCat.of (ClosedBraid w))
    (s := TopCat.ofHom s) (TopCat.hom_ext (ContinuousMap.ext h.1)) (TopCat.ofHom contract)
    (TopCat.hom_ext (ContinuousMap.ext contract_zero)) (TopCat.hom_ext (ContinuousMap.ext h.2))
    (TopCat.hom_ext (ContinuousMap.ext isometries_contract))

/-- A fixed point of the Frobenius map. -/
def fixedCoordinates (w : List (Fin (n - 1) × Bool)) : Coordinates w :=
  (fun _ ↦ ⟨(0, 1), by simp⟩, fun _ ↦ ⟨lp.single 2 0 1, fun h ↦ by
    simpa using congrArg (fun z : ℓ²(ℕ, ℂ) ↦ z 0) h⟩)

theorem frobenius_fixedCoordinates : (fixedCoordinates w).frobenius = fixedCoordinates w := by
  refine Prod.ext (funext fun a ↦ Subtype.ext (Prod.ext ?_ ?_)) (funext fun q ↦ Subtype.ext ?_)
  · exact zero_pow two_ne_zero
  · exact one_pow 2
  · refine lp.ext (funext fun i ↦ ?_)
    change (lp.single 2 0 (1 : ℂ) : ℓ²(ℕ, ℂ)) i ^ 2 = (lp.single 2 0 (1 : ℂ) : ℓ²(ℕ, ℂ)) i
    obtain rfl | hi := eq_or_ne i 0
    · simp
    · simp [hi]

variable (w)

/-- The points over a fixed point of the Frobenius map whose closing numbers have absolute value
one. -/
def fibre : C(Fin n → Circle, ClosedBraid w) where
  toFun c := mk (fixedCoordinates w, fun q ↦ Circle.toUnits (c q))
  continuous_toFun := mk.continuous.comp (continuous_const.prodMk (continuous_pi fun q ↦
    Units.isEmbedding_val₀.continuous_iff.2 (continuous_subtype_val.comp (continuous_apply q))))

theorem frobenius_fibre (c : Fin n → Circle) : (fibre w c).frobenius = fibre w (c ^ 2) :=
  congrArg mk (Prod.ext frobenius_fixedCoordinates
    (funext fun q ↦ (map_pow Circle.toUnits (c q) 2).symm))

theorem cut_fibre (c : Fin n → Circle) : cut (fibre w c) = cut (fibre w 1) :=
  (cut_mk _).trans (cut_mk _).symm

theorem isometries_fibre (c : Fin n → Circle) :
    isometries w (fibre w c) = c⁻¹ • isometries w (fibre w 1) := by
  refine Subtype.ext (Prod.ext (cut_fibre w c) (funext fun q ↦ ?_))
  change UnitVector.isometry _ ((phase (Circle.toUnits (c q)))⁻¹ • _) =
    ((c q)⁻¹ : Circle) • UnitVector.isometry _ ((phase (Circle.toUnits 1))⁻¹ • _)
  rw [phase_toUnits, phase_toUnits, inv_one, one_smul, UnitVector.isometry_smul_right]
  rfl

end ClosedBraid

end WebsterWilliamson
