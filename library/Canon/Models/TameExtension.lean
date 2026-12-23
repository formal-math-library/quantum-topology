import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

namespace TameExtensionModel

open WithConv HopfAlgebra AlgebraicGeometry

/-- The twisted product `K × A` with cocycle `(f, g) ↦ χ(f)^{ν(g)}`. -/
@[ext]
structure TwistedProd {K A : Type*} [CommGroup K] [Group A] (χ : A →* K)
    (ν : A →* Multiplicative ℤ) where
  /-- The central coordinate. -/
  fst : K
  /-- The coordinate in `A`. -/
  snd : A

namespace TwistedProd

variable {K A : Type*} [CommGroup K] [Group A] (χ : A →* K) (ν : A →* Multiplicative ℤ)

/-- The twisted product `(a, f)(b, g) = (a b χ(f)^{ν(g)}, f g)`. -/
scoped instance : Mul (TwistedProd χ ν) :=
  ⟨fun x y => ⟨x.fst * y.fst * χ x.snd ^ (ν y.snd).toAdd, x.snd * y.snd⟩⟩

/-- The unit `(1, 1)`. -/
scoped instance : One (TwistedProd χ ν) := ⟨⟨1, 1⟩⟩

/-- The inverse `(a, f)⁻¹ = (a⁻¹ χ(f)^{ν(f)}, f⁻¹)`. -/
scoped instance : Inv (TwistedProd χ ν) :=
  ⟨fun x => ⟨x.fst⁻¹ * χ x.snd ^ (ν x.snd).toAdd, x.snd⁻¹⟩⟩

/-- The product of the twisted product, coordinatewise. -/
theorem mul_def (x y : TwistedProd χ ν) :
    x * y = ⟨x.fst * y.fst * χ x.snd ^ (ν y.snd).toAdd, x.snd * y.snd⟩ := rfl

/-- The unit of the twisted product. -/
theorem one_def : (1 : TwistedProd χ ν) = ⟨1, 1⟩ := rfl

/-- The inverse of the twisted product, coordinatewise. -/
theorem inv_def (x : TwistedProd χ ν) :
    x⁻¹ = ⟨x.fst⁻¹ * χ x.snd ^ (ν x.snd).toAdd, x.snd⁻¹⟩ := rfl

/-- The twisted product is a group (the cocycle `χ(f)^{ν(g)}` is bimultiplicative). -/
scoped instance : Group (TwistedProd χ ν) where
  mul_assoc x y z := by
    ext
    · simp only [mul_def, map_mul, toAdd_mul, zpow_add, mul_zpow, mul_assoc, mul_comm,
        mul_left_comm]
    · simp only [mul_def, mul_assoc]
  one_mul x := by ext <;> simp [mul_def, one_def]
  mul_one x := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel x := by ext <;> simp [mul_def, inv_def, one_def]

end TwistedProd

open TwistedProd

/-- Evaluation at the coordinate `T`: the homomorphism `𝔾_m(R) → Rˣ` (onto by `evalT_gmLoop`;
injectivity not proved here), `f ↦ f(T)`. -/
def evalT (R : Type*) [CommRing R] [Algebra ℚ R] : Points ℚ (LaurentPolynomial ℚ) R →* Rˣ :=
  Units.map
    { toFun := fun f => f.ofConv (LaurentPolynomial.T 1)
      map_one' := by
        rw [AlgHom.convOne_apply, LaurentPolynomial.T, AddMonoidAlgebra.counit_single]
        simp
      map_mul' := fun f g => by
        rw [AlgHom.convMul_apply, LaurentPolynomial.T, AddMonoidAlgebra.comul_single]
        simp }

/-- The `t`-adic order `ℚ((t))ˣ → ℤ`. -/
def ord : (LaurentSeries ℚ)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (u : LaurentSeries ℚ).order
  map_one' := by simp [HahnSeries.order_one]
  map_mul' u v := by
    rw [Units.val_mul, HahnSeries.order_mul u.ne_zero v.ne_zero, ofAdd_add]

/-- The leading coefficient `ℚ((t))ˣ → ℚˣ`. -/
def lc : (LaurentSeries ℚ)ˣ →* ℚˣ where
  toFun u := Units.mk0 (u : LaurentSeries ℚ).leadingCoeff (HahnSeries.leadingCoeff_ne_zero.mpr
    u.ne_zero)
  map_one' := Units.ext (by simp [HahnSeries.leadingCoeff_one])
  map_mul' u v := Units.ext (by simp [HahnSeries.leadingCoeff_mul])

/-- The order of a loop of `𝔾_m`, `ord(f(T))`. -/
def loopOrd : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ →* Multiplicative ℤ :=
  ord.comp (evalT (LaurentSeries ℚ))

/-- The leading coefficient of a loop of `𝔾_m`, `lc(f(T))`. -/
def loopLc : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ →* ℚˣ :=
  lc.comp (evalT (LaurentSeries ℚ))

/-- A loop coming from an arc has order `≤ 0` (its constant coefficient is a unit). -/
theorem loopOrd_toLoopGroup_le (g : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    (loopOrd (ArcGroup.toLoopGroup ℚ _ ℚ g)).toAdd ≤ 0 := by
  have hc : PowerSeries.constantCoeff ((evalT (PowerSeries ℚ) g : PowerSeries ℚ)) ≠ 0 :=
    ((evalT (PowerSeries ℚ) g).isUnit.map PowerSeries.constantCoeff).ne_zero
  have hx : (evalT (LaurentSeries ℚ) (ArcGroup.toLoopGroup ℚ _ ℚ g) : LaurentSeries ℚ) =
      HahnSeries.ofPowerSeries ℤ ℚ (evalT (PowerSeries ℚ) g) := rfl
  change (evalT (LaurentSeries ℚ) (ArcGroup.toLoopGroup ℚ _ ℚ g) : LaurentSeries ℚ).order ≤ 0
  rw [hx]
  refine HahnSeries.order_le_of_coeff_ne_zero ?_
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (evalT (PowerSeries ℚ) g : PowerSeries ℚ) 0
  simp only [Nat.cast_zero] at this
  rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hc

/-- A loop coming from an arc has order `0`. -/
theorem loopOrd_toLoopGroup (g : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    loopOrd (ArcGroup.toLoopGroup ℚ _ ℚ g) = 1 := by
  have h1 := loopOrd_toLoopGroup_le g
  have h2 := loopOrd_toLoopGroup_le g⁻¹
  have h3 : (loopOrd (ArcGroup.toLoopGroup ℚ _ ℚ g)).toAdd +
      (loopOrd (ArcGroup.toLoopGroup ℚ _ ℚ g⁻¹)).toAdd = 0 := by
    rw [← toAdd_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, toAdd_one]
  exact toAdd_eq_zero.mp (by omega)

/-- The Heisenberg-type central extension `ℚˣ × 𝔾_m(ℚ((t)))`, cocycle `lc(f)^{ord g}`. -/
abbrev TameExt := TwistedProd loopLc loopOrd

/-- The projection `ℚˣ ×_c G(ℚ((t))) → G(ℚ((t)))`, `(a, f) ↦ f`. -/
def projHom : TameExt →* LoopGroup ℚ (LaurentPolynomial ℚ) ℚ where
  toFun := TwistedProd.snd
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The central `ℚˣ`, `z ↦ (z, 1)`. -/
def centralHom : ℚˣ →* TameExt where
  toFun z := ⟨z, 1⟩
  map_one' := rfl
  map_mul' z w := by ext <;> simp [TwistedProd.mul_def]

/-- The splitting over the arcs, `g ↦ (1, g)` (a homomorphism because arcs have order `0`). -/
def splittingHom : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ →* TameExt where
  toFun g := ⟨1, ArcGroup.toLoopGroup ℚ _ ℚ g⟩
  map_one' := by ext <;> simp [TwistedProd.one_def]
  map_mul' g h := by ext <;> simp [TwistedProd.mul_def, loopOrd_toLoopGroup]

/-- The projection is onto. -/
theorem projHom_surjective : Function.Surjective projHom := fun g => ⟨⟨1, g⟩, rfl⟩

/-- The central map is injective. -/
theorem centralHom_injective : Function.Injective centralHom :=
  fun _ _ h => congrArg TwistedProd.fst h

/-- Exactness: the image of the central `ℚˣ` is the kernel of the projection. -/
theorem range_centralHom : centralHom.range = projHom.ker := by
  ext ⟨a, f⟩
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨_, hz⟩
    exact (congrArg TwistedProd.snd hz).symm
  · intro hf
    exact ⟨a, by change (⟨a, 1⟩ : TameExt) = ⟨a, f⟩; rw [show f = 1 from hf]⟩

/-- The image of the central `ℚˣ` is central. -/
theorem centralHom_mem_center (z : ℚˣ) : centralHom z ∈ Subgroup.center TameExt :=
  Subgroup.mem_center_iff.mpr fun g => by
    ext <;> simp [centralHom, TwistedProd.mul_def, mul_comm]

/-- The splitting lifts the inclusion of arcs into loops. -/
theorem projHom_comp_splittingHom :
    projHom.comp splittingHom = ArcGroup.toLoopGroup ℚ (LaurentPolynomial ℚ) ℚ :=
  MonoidHom.ext fun _ => rfl

/-- The point of `𝔾_m(R)` given by a unit `u` (`T ↦ u`). -/
def gmLoop {R : Type*} [CommRing R] [Algebra ℚ R] (u : Rˣ) : Points ℚ (LaurentPolynomial ℚ) R :=
  Points.ofAlgHom ℚ _ (AddMonoidAlgebra.lift ℚ R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u)))

/-- `gmLoop` is a right inverse of evaluation at `T`. -/
theorem evalT_gmLoop {R : Type*} [CommRing R] [Algebra ℚ R] (u : Rˣ) :
    evalT R (gmLoop u) = u := by
  ext
  change AddMonoidAlgebra.lift ℚ R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u))
    (LaurentPolynomial.T 1) = u
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
  simp

/-- The uniformiser `t ∈ ℚ((t))ˣ`. -/
def tUnit : (LaurentSeries ℚ)ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by rw [HahnSeries.single_mul_single]; simp
  inv_val := by rw [HahnSeries.single_mul_single]; simp

/-- The constant `2 ∈ ℚ((t))ˣ`. -/
def twoUnit : (LaurentSeries ℚ)ˣ where
  val := HahnSeries.single 0 2
  inv := HahnSeries.single 0 2⁻¹
  val_inv := by rw [HahnSeries.single_mul_single]; norm_num
  inv_val := by rw [HahnSeries.single_mul_single]; norm_num

/-- The `t`-adic order of `t` is `1`. -/
theorem ord_tUnit : (ord tUnit).toAdd = 1 := HahnSeries.order_single one_ne_zero

/-- The `t`-adic order of the constant `2` is `0`. -/
theorem ord_twoUnit : (ord twoUnit).toAdd = 0 := HahnSeries.order_single (by norm_num)

/-- The leading coefficient of the constant `2` is `2`. -/
theorem lc_twoUnit : ((lc twoUnit : ℚˣ) : ℚ) = 2 := HahnSeries.leadingCoeff_of_single

/-- The commutator of the lifts of `2` and `t` is the central `2` (the tame symbol `{2, t}`):
`(1, 2)(1, t) = (2, 1) (1, t)(1, 2)`. -/
theorem lift_two_mul_lift_t :
    (⟨1, gmLoop twoUnit⟩ : TameExt) * ⟨1, gmLoop tUnit⟩ =
      centralHom (Units.mk0 2 two_ne_zero) * ((⟨1, gmLoop tUnit⟩ : TameExt) *
        ⟨1, gmLoop twoUnit⟩) := by
  have hlt : loopLc (gmLoop tUnit) ^ (loopOrd (gmLoop twoUnit)).toAdd = 1 := by
    simp only [loopOrd, loopLc, MonoidHom.comp_apply, evalT_gmLoop, ord_twoUnit, zpow_zero]
  have hl2 : loopLc (gmLoop twoUnit) ^ (loopOrd (gmLoop tUnit)).toAdd =
      Units.mk0 2 two_ne_zero := by
    simp only [loopOrd, loopLc, MonoidHom.comp_apply, evalT_gmLoop, ord_tUnit, zpow_one]
    exact Units.ext lc_twoUnit
  have hc : gmLoop twoUnit * gmLoop tUnit = gmLoop tUnit * gmLoop twoUnit :=
    Units.ext (mul_comm (G := WithConv (LaurentPolynomial ℚ →ₐ[ℚ] LaurentSeries ℚ)) _ _)
  simp only [TwistedProd.mul_def, centralHom, MonoidHom.coe_mk, OneHom.coe_mk, one_mul,
    hlt, hl2, mul_one, map_one, one_zpow, hc]

/-- No homomorphism `ℚˣ ×_c G(ℚ((t))) → ℚˣ` retracts the central `ℚˣ`: the extension is not
split (the central `2` is a commutator, and `ℚˣ` is commutative). -/
theorem not_exists_retraction : ¬ ∃ r : TameExt →* ℚˣ, r.comp centralHom = MonoidHom.id _ := by
  rintro ⟨r, hr⟩
  have h := congrArg r lift_two_mul_lift_t
  simp only [map_mul] at h
  have h2 : r (centralHom (Units.mk0 2 two_ne_zero)) = Units.mk0 2 two_ne_zero :=
    DFunLike.congr_fun hr _
  rw [h2, mul_comm (r _) (r _)] at h
  have h3 := congrArg Units.val (mul_eq_right.mp h.symm)
  norm_num at h3

end TameExtensionModel
