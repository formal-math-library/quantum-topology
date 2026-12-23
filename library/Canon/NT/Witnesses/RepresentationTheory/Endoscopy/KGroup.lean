import Canon.RepresentationTheory.Endoscopy.KGroup
import Canon.RepresentationTheory.Endoscopy.KGroup.Sanity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
open scoped TensorProduct

namespace NT.Witnesses.RepresentationTheory.Endoscopy.KGroup

section U1Group

variable (k : Type) [Field k]

/-- The matrix `[[a, -b], [b, a]]`. -/
abbrev rotMat {R : Type} [CommRing R] (a b : R) : Matrix (Fin 2) (Fin 2) R := !![a, -b; b, a]

theorem rotMat_mul {R : Type} [CommRing R] (a b c d : R) :
    rotMat a b * rotMat c d = rotMat (a * c - b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem rotMat_one {R : Type} [CommRing R] : rotMat (1 : R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_rotMat {R : Type} [CommRing R] (a b : R) : (rotMat a b).det = a ^ 2 + b ^ 2 := by
  simp [Matrix.det_fin_two]
  ring

/-- The unit `[[a, -b], [b, a]]` for `a² + b² = 1`, with inverse `[[a, b], [-b, a]]`. -/
def rotUnit {R : Type} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = 1) :
    (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := rotMat a b
  inv := rotMat a (-b)
  val_inv := by
    rw [rotMat_mul, ← rotMat_one]
    congr 1
    · linear_combination h
    · ring
  inv_val := by
    rw [rotMat_mul, ← rotMat_one]
    congr 1
    · linear_combination h
    · ring

/-- `U(1)(R) ⊆ GL₂(R)`: the units `[[a, -b], [b, a]]` of determinant `a² + b² = 1`. -/
def u1Sub (R : Type) [CommRing R] : Subgroup (Matrix (Fin 2) (Fin 2) R)ˣ where
  carrier := {g | ∃ (a b : R) (h : a ^ 2 + b ^ 2 = 1), g = rotUnit a b h}
  mul_mem' := by
    rintro _ _ ⟨a, b, h, rfl⟩ ⟨c, d, h', rfl⟩
    refine ⟨a * c - b * d, a * d + b * c, ?_, Units.ext (rotMat_mul a b c d)⟩
    linear_combination (c ^ 2 + d ^ 2) * h + h'
  one_mem' := ⟨1, 0, by ring, Units.ext rotMat_one.symm⟩
  inv_mem' := by
    rintro _ ⟨a, b, h, rfl⟩
    exact ⟨a, -b, by linear_combination h, Units.ext rfl⟩

theorem mem_u1Sub {R : Type} [CommRing R] (g : u1Sub R) :
    ∃ (a b : R) (h : a ^ 2 + b ^ 2 = 1), (g : (Matrix (Fin 2) (Fin 2) R)ˣ) = rotUnit a b h :=
  g.2

/-- The entry `a` of `[[a, -b], [b, a]] ∈ U(1)(R)`. -/
def u1A {R : Type} [CommRing R] (g : u1Sub R) : R :=
  ((g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 0 0

/-- The entry `b` of `[[a, -b], [b, a]] ∈ U(1)(R)`. -/
def u1B {R : Type} [CommRing R] (g : u1Sub R) : R :=
  ((g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0

theorem u1_eq_rotMat {R : Type} [CommRing R] (g : u1Sub R) :
    ((g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) = rotMat (u1A g) (u1B g) := by
  obtain ⟨a, b, h, hg⟩ := mem_u1Sub g
  simp only [u1A, u1B, hg, rotUnit]
  simp

theorem u1A_sq_add_u1B_sq {R : Type} [CommRing R] (g : u1Sub R) :
    u1A g ^ 2 + u1B g ^ 2 = 1 := by
  obtain ⟨a, b, h, hg⟩ := mem_u1Sub g
  simpa [u1A, u1B, hg, rotUnit] using h

theorem u1_ext {R : Type} [CommRing R] {g g' : u1Sub R} (ha : u1A g = u1A g')
    (hb : u1B g = u1B g') : g = g' :=
  Subtype.ext (Units.ext (by rw [u1_eq_rotMat, u1_eq_rotMat, ha, hb]))

theorem u1A_mul {R : Type} [CommRing R] (g h : u1Sub R) :
    u1A (g * h) = u1A g * u1A h - u1B g * u1B h := by
  change (((g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) *
    ((h : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R)) 0 0 = _
  rw [u1_eq_rotMat g, u1_eq_rotMat h, rotMat_mul]
  simp

theorem u1B_mul {R : Type} [CommRing R] (g h : u1Sub R) :
    u1B (g * h) = u1A g * u1B h + u1B g * u1A h := by
  change (((g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) *
    ((h : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R)) 1 0 = _
  rw [u1_eq_rotMat g, u1_eq_rotMat h, rotMat_mul]
  simp

theorem u1A_one {R : Type} [CommRing R] : u1A (1 : u1Sub R) = 1 :=
  Matrix.one_apply_eq (0 : Fin 2)

theorem u1B_one {R : Type} [CommRing R] : u1B (1 : u1Sub R) = 0 :=
  Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)

theorem u1_mul_comm {R : Type} [CommRing R] (g h : u1Sub R) : g * h = h * g :=
  u1_ext (by rw [u1A_mul, u1A_mul]; ring) (by rw [u1B_mul, u1B_mul]; ring)

/-- The point `[[a, -b], [b, a]]` of `U(1)(R)`. -/
def u1Mk {R : Type} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = 1) : u1Sub R :=
  ⟨rotUnit a b h, a, b, h, rfl⟩

@[simp] theorem u1A_u1Mk {R : Type} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = 1) :
    u1A (u1Mk a b h) = a := by simp [u1A, u1Mk, rotUnit]

@[simp] theorem u1B_u1Mk {R : Type} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = 1) :
    u1B (u1Mk a b h) = b := by simp [u1B, u1Mk, rotUnit]

/-- `U(1)(R) → U(1)(S)` along `f : R → S`, entrywise. -/
def u1Map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : u1Sub R →* u1Sub S :=
  MonoidHom.codRestrict ((Units.map (f.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom).comp
    (u1Sub R).subtype) (u1Sub S) fun g => by
      refine ⟨f (u1A g), f (u1B g), by rw [← map_pow, ← map_pow, ← map_add, u1A_sq_add_u1B_sq,
        map_one], Units.ext ?_⟩
      change f.mapMatrix ((g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) = _
      rw [u1_eq_rotMat]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotUnit]

@[simp] theorem u1A_u1Map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : u1Sub R) :
    u1A (u1Map f g) = f (u1A g) := rfl

@[simp] theorem u1B_u1Map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : u1Sub R) :
    u1B (u1Map f g) = f (u1B g) := rfl

/-- The group functor `U(1) : R ↦ {[[a, -b], [b, a]] : a² + b² = 1}` over `k`. -/
def u1 : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj R := GrpCat.of (u1Sub R)
  map f := GrpCat.ofHom (u1Map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => u1_ext rfl rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => u1_ext rfl rfl)

/-- The coordinate ring `k[x, y]/(x² + y² - 1)` of `U(1)`. -/
abbrev u1Ring : Type :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :
    MvPolynomial (Fin 2) k)}

/-- The coordinate `x`. -/
abbrev u1X : u1Ring k := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `y`. -/
abbrev u1Y : u1Ring k := Ideal.Quotient.mk _ (MvPolynomial.X 1)

theorem u1X_sq_add_u1Y_sq : u1X k ^ 2 + u1Y k ^ 2 = 1 := by
  rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_add, ← map_one (Ideal.Quotient.mk _), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- The `k`-algebra map `k[x, y]/(x² + y² - 1) → Y`, `x ↦ a`, `y ↦ b`. -/
def u1Lift {Y : Type} [CommRing Y] [Algebra k Y] (a b : Y) (h : a ^ 2 + b ^ 2 = 1) :
    u1Ring k →ₐ[k] Y :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![a, b]) fun p hp => by
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp [h]

@[simp] theorem u1Lift_x {Y : Type} [CommRing Y] [Algebra k Y] (a b : Y)
    (h : a ^ 2 + b ^ 2 = 1) : u1Lift k a b h (u1X k) = a := by
  change MvPolynomial.aeval ![a, b] (MvPolynomial.X 0) = a
  simp

@[simp] theorem u1Lift_y {Y : Type} [CommRing Y] [Algebra k Y] (a b : Y)
    (h : a ^ 2 + b ^ 2 = 1) : u1Lift k a b h (u1Y k) = b := by
  change MvPolynomial.aeval ![a, b] (MvPolynomial.X 1) = b
  simp

theorem u1Ring_algHom_ext {Y : Type} [CommRing Y] [Algebra k Y] {f g : u1Ring k →ₐ[k] Y}
    (hx : f (u1X k) = g (u1X k)) (hy : f (u1Y k) = g (u1Y k)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- `k[x, y]/(x² + y² - 1)` corepresents `U(1)`. -/
def u1Corep : (u1 k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k (u1Ring k)) where
  homEquiv {Y} :=
    { toFun := fun f => u1Mk (f.hom (u1X k)) (f.hom (u1Y k)) (by
        rw [← map_one f.hom, ← u1X_sq_add_u1Y_sq k, map_add, map_pow, map_pow])
      invFun := fun g => CommAlgCat.ofHom (u1Lift k (u1A (g : u1Sub Y)) (u1B (g : u1Sub Y))
        (u1A_sq_add_u1B_sq _))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply u1Ring_algHom_ext <;> simp
      right_inv := fun g => u1_ext (by simp) (by simp) }
  homEquiv_comp g f := u1_ext rfl rfl

instance : (u1 k ⋙ forget GrpCat).IsCorepresentable :=
  (u1Corep k).isCorepresentable

end U1Group

section U1Linear

open NT.Witnesses.AlgebraicGeometry.Shimura.Datum.Adelic

variable (k : Type) [Field k]

/-- The representation `U(1) ⊆ GL₂` on `k²`. -/
def u1Rep : u1 k ⟶ Module.generalLinearGroupFunctor k (Fin 2 → k) where
  app R := GrpCat.ofHom (((glMatEquiv k 2 R).symm.toMonoidHom).comp (u1Sub R).subtype)
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun (g : u1Sub R) =>
    (glMatEquiv k 2 S).injective (by
      change glMatEquiv k 2 S ((glMatEquiv k 2 S).symm
          ((u1Map φ.hom.toRingHom g : u1Sub S) : (Matrix (Fin 2) (Fin 2) S)ˣ)) =
        glMatEquiv k 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv k 2 R).symm (g : (Matrix (Fin 2) (Fin 2) R)ˣ)))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      rfl))

/-- The universal point `[[x, -y], [y, x]] ∈ U(1)(k[x, y]/(x² + y² - 1))`. -/
def u1Univ : u1Sub (u1Ring k) := u1Mk (u1X k) (u1Y k) (u1X_sq_add_u1Y_sq k)

theorem u1Corep_id : (u1Corep k).homEquiv (𝟙 (CommAlgCat.of k (u1Ring k))) = u1Univ k := rfl

/-- `U(1) ⊆ GL₂` is faithful (a closed embedding). -/
theorem isFaithful_u1Rep : Representation.IsFaithful (u1Rep k) := by
  refine isClosedEmbedding_of_corep (u1Corep k) (glCorep k 2) _ ?_
  set c' := (glCorep k 2).homEquiv.symm (((u1Rep k).app _).hom
    ((u1Corep k).homEquiv (𝟙 _)))
  have hg : glMatEquiv k 2 _ (((u1Rep k).app _).hom ((u1Corep k).homEquiv (𝟙 _))) =
      ((u1Univ k : u1Sub (u1Ring k)) : (Matrix (Fin 2) (Fin 2) (u1Ring k))ˣ) :=
    MulEquiv.apply_symm_apply _ _
  have hx : u1X k ∈ c'.hom.range :=
    (AlgHom.mem_range _).mpr ⟨Ideal.Quotient.mk _ (MvPolynomial.X (false, 0, 0)),
      (glCorep_symm_apply k 2 _ _ false 0 0).trans (by
        rw [if_neg Bool.false_ne_true, hg]
        exact u1A_u1Mk _ _ _)⟩
  have hy : u1Y k ∈ c'.hom.range :=
    (AlgHom.mem_range _).mpr ⟨Ideal.Quotient.mk _ (MvPolynomial.X (false, 1, 0)),
      (glCorep_symm_apply k 2 _ _ false 1 0).trans (by
        rw [if_neg Bool.false_ne_true, hg]
        exact u1B_u1Mk _ _ _)⟩
  intro z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine (AlgHom.mem_range _).mp ?_
  induction q using MvPolynomial.induction_on with
  | C a => exact (c'.hom.range).algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · exact hx
    · exact hy

/-- `U(1)` is linear. -/
theorem isLinear_u1 : IsLinear (u1 k) :=
  ⟨Fin 2 → k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    u1Rep k, isFaithful_u1Rep k⟩

end U1Linear

section U1Geometry

local notation "𝔽₃" => ZMod 3
local notation "K̄" => AlgebraicClosure (ZMod 3)

instance charP_closure : CharP K̄ 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) _).injective 3

theorem two_ne_zero_closure : (2 : K̄) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff K̄ 3 2).mp (by exact_mod_cast h)
  omega

/-- A square root `ι` of `-1` in `𝔽̄_3`. -/
def sqrtNegOne : K̄ := (IsAlgClosed.exists_eq_mul_self (-1 : K̄)).choose

theorem sqrtNegOne_mul_self : sqrtNegOne * sqrtNegOne = -1 :=
  (IsAlgClosed.exists_eq_mul_self (-1 : K̄)).choose_spec.symm

theorem sqrtNegOne_ne_zero : sqrtNegOne ≠ 0 := fun h => by
  have := sqrtNegOne_mul_self
  rw [h, zero_mul] at this
  exact one_ne_zero (neg_eq_zero.mp this.symm)

/-- `K̄[t, t⁻¹]`. -/
abbrev laurentBar : Type := LaurentPolynomial K̄

/-- `K̄ ⊗ 𝔽_3[x, y]/(x² + y² - 1)`. -/
abbrev tensorBar : Type := K̄ ⊗[𝔽₃] u1Ring 𝔽₃

/-- `𝔽_3[x, y]/(x² + y² - 1) → K̄ ⊗ 𝔽_3[x, y]/(x² + y² - 1)`. -/
abbrev incR : u1Ring 𝔽₃ →+* tensorBar :=
  (Algebra.TensorProduct.includeRight : u1Ring 𝔽₃ →ₐ[𝔽₃] tensorBar).toRingHom

/-- `x ↦ (t + t⁻¹)/2`, `y ↦ (t - t⁻¹)/(2ι)`: `U(1)` becomes `𝔾_m` over `K̄`. -/
def u1ToLaurent : u1Ring 𝔽₃ →ₐ[𝔽₃] laurentBar :=
  u1Lift 𝔽₃ (algebraMap K̄ laurentBar 2⁻¹ * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)))
    (algebraMap K̄ laurentBar (2 * sqrtNegOne)⁻¹ *
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))) (by
    have E1 : algebraMap K̄ laurentBar 2⁻¹ ^ 2 + algebraMap K̄ laurentBar (2 * sqrtNegOne)⁻¹ ^ 2
        = 0 := by
      rw [← map_pow, ← map_pow, ← map_add]
      convert map_zero (algebraMap K̄ laurentBar)
      have := two_ne_zero_closure
      have := sqrtNegOne_ne_zero
      field_simp
      linear_combination sqrtNegOne_mul_self
    have E2 : 4 * algebraMap K̄ laurentBar 2⁻¹ ^ 2 = 1 := by
      rw [← map_pow, ← map_ofNat (algebraMap K̄ laurentBar) 4, ← map_mul]
      convert map_one (algebraMap K̄ laurentBar)
      have := two_ne_zero_closure
      field_simp
      norm_num
    have E3 : (LaurentPolynomial.T 1 : laurentBar) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    linear_combination (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : laurentBar) ^ 2 * E1 +
      (LaurentPolynomial.T 1 : laurentBar) * LaurentPolynomial.T (-1) * E2 + E3)

/-- `K̄ ⊗ 𝔽_3[x, y]/(x² + y² - 1) → K̄[t, t⁻¹]`. -/
def tensorToLaurent : tensorBar →ₐ[K̄] laurentBar :=
  Algebra.TensorProduct.lift (Algebra.ofId K̄ laurentBar) u1ToLaurent fun _ _ => Commute.all _ _

/-- The scalar `c ⊗ 1 ∈ K̄ ⊗ 𝔽_3[x, y]/(x² + y² - 1)`. -/
def scal (c : K̄) : tensorBar := c ⊗ₜ[𝔽₃] (1 : u1Ring 𝔽₃)

theorem scal_mul (c d : K̄) : scal c * scal d = scal (c * d) := by
  rw [scal, scal, scal, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem scal_one : scal 1 = 1 := rfl

theorem scal_two : scal 2 = 2 := by
  rw [scal, show (2 : K̄) = 1 + 1 by norm_num, TensorProduct.add_tmul,
    ← Algebra.TensorProduct.one_def]
  norm_num

theorem scal_sqrtNegOne_sq : scal sqrtNegOne ^ 2 = -1 := by
  rw [sq, scal_mul, sqrtNegOne_mul_self, scal, TensorProduct.neg_tmul,
    ← Algebra.TensorProduct.one_def]

theorem incR_sq_add_sq : incR (u1X 𝔽₃) ^ 2 + incR (u1Y 𝔽₃) ^ 2 = 1 := by
  rw [← map_one incR, ← u1X_sq_add_u1Y_sq 𝔽₃, map_add, map_pow, map_pow]

/-- `w = x + ιy ∈ (K̄ ⊗ 𝔽_3[x, y]/(x² + y² - 1))ˣ`, with inverse `x - ιy`. -/
def wUnit : tensorBarˣ where
  val := incR (u1X 𝔽₃) + scal sqrtNegOne * incR (u1Y 𝔽₃)
  inv := incR (u1X 𝔽₃) - scal sqrtNegOne * incR (u1Y 𝔽₃)
  val_inv := by
    linear_combination incR_sq_add_sq - incR (u1Y 𝔽₃) ^ 2 * scal_sqrtNegOne_sq
  inv_val := by
    linear_combination incR_sq_add_sq - incR (u1Y 𝔽₃) ^ 2 * scal_sqrtNegOne_sq

/-- `K̄[t, t⁻¹] → K̄ ⊗ 𝔽_3[x, y]/(x² + y² - 1)`, `t ↦ x + ιy`. -/
def laurentToTensor : laurentBar →ₐ[K̄] tensorBar :=
  AddMonoidAlgebra.lift K̄ _ ℤ ((Units.coeHom _).comp (zpowersHom _ wUnit))

theorem laurentToTensor_T (n : ℤ) :
    laurentToTensor (LaurentPolynomial.T n) = ((wUnit ^ n : tensorBarˣ) : tensorBar) := by
  change (AddMonoidAlgebra.lift K̄ tensorBar ℤ _) (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem tensorToLaurent_incR (a : u1Ring 𝔽₃) : tensorToLaurent (incR a) = u1ToLaurent a := by
  change tensorToLaurent ((1 : K̄) ⊗ₜ a) = _
  rw [tensorToLaurent, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

theorem laurentToTensor_C (c : K̄) : laurentToTensor (algebraMap K̄ laurentBar c) = scal c := by
  rw [AlgHom.commutes]
  rfl

theorem laurentToTensor_comp_tensorToLaurent :
    laurentToTensor.comp tensorToLaurent = AlgHom.id K̄ _ := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change laurentToTensor (tensorToLaurent (incR (u1X 𝔽₃))) = incR (u1X 𝔽₃)
      rw [tensorToLaurent_incR, u1ToLaurent, u1Lift_x, map_mul, map_add, laurentToTensor_C,
        laurentToTensor_T, laurentToTensor_T, zpow_one, zpow_neg, zpow_one]
      have h : scal 2⁻¹ * 2 = 1 := by
        rw [← scal_two, scal_mul, inv_mul_cancel₀ two_ne_zero_closure, scal_one]
      change scal 2⁻¹ * ((incR (u1X 𝔽₃) + scal sqrtNegOne * incR (u1Y 𝔽₃)) +
        (incR (u1X 𝔽₃) - scal sqrtNegOne * incR (u1Y 𝔽₃))) = _
      linear_combination incR (u1X 𝔽₃) * h
    · change laurentToTensor (tensorToLaurent (incR (u1Y 𝔽₃))) = incR (u1Y 𝔽₃)
      rw [tensorToLaurent_incR, u1ToLaurent, u1Lift_y, map_mul, map_sub, laurentToTensor_C,
        laurentToTensor_T, laurentToTensor_T, zpow_one, zpow_neg, zpow_one]
      have h : scal (2 * sqrtNegOne)⁻¹ * (2 * scal sqrtNegOne) = 1 := by
        rw [← scal_two, scal_mul, scal_mul,
          inv_mul_cancel₀ (mul_ne_zero two_ne_zero_closure sqrtNegOne_ne_zero), scal_one]
      change scal (2 * sqrtNegOne)⁻¹ * ((incR (u1X 𝔽₃) + scal sqrtNegOne * incR (u1Y 𝔽₃)) -
        (incR (u1X 𝔽₃) - scal sqrtNegOne * incR (u1Y 𝔽₃))) = _
      linear_combination incR (u1Y 𝔽₃) * h

theorem injective_tensorToLaurent : Function.Injective tensorToLaurent := fun a b h => by
  have h' := congrArg laurentToTensor h
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, laurentToTensor_comp_tensorToLaurent] at h'
  exact h'

theorem isReduced_tensorBar : IsReduced tensorBar :=
  isReduced_of_injective (R := tensorBar) (S := laurentBar) (AlgHom.toRingHom tensorToLaurent)
    injective_tensorToLaurent

theorem injective_incR : Function.Injective incR :=
  Algebra.TensorProduct.includeRight_injective (R := 𝔽₃) (A := K̄) (B := u1Ring 𝔽₃)
    (algebraMap 𝔽₃ K̄).injective

instance isDomain_u1Ring : IsDomain (u1Ring 𝔽₃) :=
  Function.Injective.isDomain (tensorToLaurent.toRingHom.comp incR)
    (injective_tensorToLaurent.comp injective_incR)

instance finiteType_u1Ring : Algebra.FiniteType 𝔽₃ (u1Ring 𝔽₃) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ 𝔽₃ _)
    (Ideal.Quotient.mkₐ_surjective 𝔽₃ _)

/-- `U(1)` is smooth: `K̄ ⊗ 𝔽_3[x, y]/(x² + y² - 1) ↪ K̄[t, t⁻¹]` is reduced. -/
theorem isSmooth_u1 : IsSmooth (u1 𝔽₃) := by
  let e := CommAlgCat.algEquivOfIso (u1Corep 𝔽₃).isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType 𝔽₃ (u1Ring 𝔽₃))) e, ?_⟩
  have : Algebra.IsGeometricallyReduced 𝔽₃ (u1Ring 𝔽₃) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_tensorBar
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- `U(1)` is connected: `𝔽_3[x, y]/(x² + y² - 1)` is a domain. -/
theorem isConnected_u1 : IsConnected (u1 𝔽₃) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (u1Corep 𝔽₃).isoCoreprX).toRingEquiv
  exact e.connectedSpace_iff.mp inferInstance

/-- The character `[[a, -b], [b, a]] ↦ a + jb` of `U(1)(S)`, `j² = -1`. -/
def u1Char {S : Type} [CommRing S] (j : S) (hj : j * j = -1) : u1Sub S →* S where
  toFun g := u1A g + j * u1B g
  map_one' := by rw [u1A_one, u1B_one, mul_zero, add_zero]
  map_mul' g h := by
    rw [u1A_mul, u1B_mul]
    linear_combination (-(u1B g * u1B h)) * hj

theorem eq_one_of_pow_eq_one (c : K̄) (m : ℕ) (h : c ^ (3 ^ m) = 1) : c = 1 := by
  have h2 : (c - 1) ^ (3 ^ m) = 0 := by rw [sub_pow_char_pow, one_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ (by norm_num)) |>.mp h2)

/-- A unipotent element of an algebra over `K̄` has `3`-power order. -/
theorem exists_pow_eq_one_of_isNilpotent {E : Type} [Ring E] [Algebra K̄ E] {x : E}
    (hx : IsNilpotent (x - 1)) : ∃ m : ℕ, x ^ (3 ^ m) = 1 := by
  obtain ⟨N, hN⟩ := hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP E 3 := charP_of_injective_algebraMap (algebraMap K̄ E).injective 3
  refine ⟨N, ?_⟩
  have hle : N ≤ 3 ^ N := (Nat.lt_pow_self (by norm_num)).le
  have h0 : (x - 1) ^ (3 ^ N) = 0 := pow_eq_zero_of_le hle hN
  rw [sub_pow_char_pow_of_commute 3 N (Commute.one_right x), one_pow, sub_eq_zero] at h0
  exact h0

/-- Nullstellensatz: on a finite-type `𝔽_3`-algebra `X` with `K̄ ⊗ X` reduced, a function vanishing
at every `K̄`-point is zero. -/
theorem eq_zero_of_forall_algHom {X : Type} [CommRing X] [Algebra 𝔽₃ X]
    [Algebra.FiniteType 𝔽₃ X] (hred : IsReduced (K̄ ⊗[𝔽₃] X)) (r : X)
    (h : ∀ φ : X →ₐ[𝔽₃] K̄, φ r = 0) : r = 0 := by
  let B := K̄ ⊗[𝔽₃] X
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K̄)
  let z : B := (1 : K̄) ⊗ₜ r
  have hmax : ∀ M : Ideal B, M.IsMaximal → z ∈ M := by
    intro M hM
    let L := B ⧸ M
    let _ : Field L := Ideal.Quotient.field M
    have : Module.Finite K̄ L := finite_of_finite_type_of_isJacobsonRing _ _
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K̄) (K := L)
    let eL := AlgEquiv.ofBijective (Algebra.ofId K̄ L) hbij
    let ψ : B →ₐ[K̄] K̄ := eL.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ M)
    have h3 : ψ z = 0 := h ((ψ.restrictScalars 𝔽₃).comp Algebra.TensorProduct.includeRight)
    have h4 : Ideal.Quotient.mkₐ K̄ M z = 0 := by
      have := congrArg eL h3
      rw [map_zero] at this
      exact (eL.apply_symm_apply _).symm.trans this
    exact (Ideal.Quotient.eq_zero_iff_mem (I := M)).mp h4
  have hrad : (⊥ : Ideal B).IsRadical := fun x ⟨k, hk⟩ =>
    (Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨k, Ideal.mem_bot.mp hk⟩))
  have hz : z ∈ (⊥ : Ideal B).jacobson := Ideal.mem_sInf.mpr fun M ⟨_, hM⟩ => hmax M hM
  rw [IsJacobsonRing.out this hrad, Ideal.mem_bot] at hz
  have hinj := Algebra.TensorProduct.includeRight_injective (R := 𝔽₃)
    (A := K̄) (B := X) (algebraMap 𝔽₃ _).injective
  exact hinj (hz.trans (map_zero _).symm)

end U1Geometry

section U1Form

open AlgebraicGroup AlgebraicGroup.KGroup.Sanity HopfAlgebra

local notation "𝔽₃" => ZMod 3
local notation "𝔽₉" => GaloisField 3 2

theorem exists_mul_self_eq_neg_one : ∃ j : 𝔽₉, j * j = -1 := by
  let _ : Fintype 𝔽₉ := Fintype.ofFinite _
  have hc : Fintype.card 𝔽₉ = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 two_ne_zero]
    norm_num
  obtain ⟨j, hj⟩ := FiniteField.isSquare_neg_one_iff.mpr (by rw [hc]; decide)
  exact ⟨j, hj.symm⟩

/-- A square root `i` of `-1` in `𝔽_9`. -/
def jE : 𝔽₉ := exists_mul_self_eq_neg_one.choose

theorem jE_mul_self : jE * jE = -1 := exists_mul_self_eq_neg_one.choose_spec

theorem linearIndependent_one_jE : LinearIndependent 𝔽₃ ![1, jE] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right one_ne_zero, rfl⟩
  · exfalso
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    have ht' : algebraMap 𝔽₃ 𝔽₉ t ≠ 0 := (map_ne_zero _).mpr ht
    have hc : algebraMap 𝔽₃ 𝔽₉ (-(s / t)) * algebraMap 𝔽₃ 𝔽₉ t = -algebraMap 𝔽₃ 𝔽₉ s := by
      rw [← map_mul, neg_mul, div_mul_cancel₀ s ht, map_neg]
    have h0 : algebraMap 𝔽₃ 𝔽₉ t * (jE - algebraMap 𝔽₃ 𝔽₉ (-(s / t))) = 0 := by
      linear_combination hst - hc
    have hj := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht')
    have h := jE_mul_self
    rw [hj, ← map_mul, ← map_one (algebraMap 𝔽₃ 𝔽₉), ← map_neg] at h
    have key : ∀ c : ZMod 3, c * c ≠ -1 := by decide
    exact key _ ((algebraMap 𝔽₃ 𝔽₉).injective h)

/-- The basis `{1, i}` of `𝔽_9` over `𝔽_3`. -/
def basisE : Module.Basis (Fin 2) 𝔽₃ 𝔽₉ :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_one_jE
    (by rw [Fintype.card_fin, GaloisField.finrank 3 two_ne_zero])

theorem basisE_zero : basisE 0 = 1 := by simp [basisE]

theorem basisE_one : basisE 1 = jE := by simp [basisE]

theorem coord_basisE (i k : Fin 2) : basisE.coord i (basisE k) = if k = i then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The non-trivial automorphism of `𝔽_9/𝔽_3` sends `i` to `-i`. -/
theorem gal_jE {σ : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉} (hσ : σ ≠ 1) : σ jE = -jE := by
  have h2 : (σ jE - jE) * (σ jE + jE) = 0 := by
    have := congrArg σ jE_mul_self
    rw [map_mul, map_neg, map_one] at this
    linear_combination this - jE_mul_self
  rcases mul_eq_zero.mp h2 with h | h
  · exfalso
    apply hσ
    have : σ.toLinearMap = LinearMap.id := basisE.ext fun i => by
      fin_cases i
      · simp [basisE_zero]
      · simp [basisE_one, sub_eq_zero.mp h]
    exact AlgEquiv.ext fun x => LinearMap.congr_fun this x
  · exact eq_neg_of_add_eq_zero_left h

variable {R : Type} [CommRing R] [Algebra 𝔽₃ R]

/-- `𝔽_9 → 𝔽_9 ⊗ R`. -/
abbrev incL : 𝔽₉ →+* 𝔽₉ ⊗[𝔽₃] R := Algebra.TensorProduct.includeLeftRingHom

/-- `R → 𝔽_9 ⊗ R`. -/
abbrev incRR : R →+* 𝔽₉ ⊗[𝔽₃] R :=
  (Algebra.TensorProduct.includeRight : R →ₐ[𝔽₃] 𝔽₉ ⊗[𝔽₃] R).toRingHom

theorem tmul_eq_incL_mul (e : 𝔽₉) (r : R) : e ⊗ₜ[𝔽₃] r = incL e * incRR r := by
  change e ⊗ₜ[𝔽₃] r = (e ⊗ₜ[𝔽₃] (1 : R)) * ((1 : 𝔽₉) ⊗ₜ[𝔽₃] r)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem incL_jE_sq : (incL jE : 𝔽₉ ⊗[𝔽₃] R) ^ 2 = -1 := by
  rw [sq, ← map_mul, jE_mul_self, map_neg, map_one]

/-- The `i`-th coordinate `𝔽_9 ⊗ R → R` in the basis `{1, i}`. -/
def coordT (i : Fin 2) : 𝔽₉ ⊗[𝔽₃] R →ₗ[𝔽₃] R :=
  (TensorProduct.lid 𝔽₃ R).toLinearMap ∘ₗ TensorProduct.map (basisE.coord i) LinearMap.id

theorem coordT_tmul (i : Fin 2) (e : 𝔽₉) (r : R) :
    coordT i (e ⊗ₜ r) = basisE.coord i e • r := by
  simp [coordT]

theorem decomp (x : 𝔽₉ ⊗[𝔽₃] R) : x = incRR (coordT 0 x) + incL jE * incRR (coordT 1 x) := by
  rw [← tmul_eq_incL_mul]
  change x = (1 : 𝔽₉) ⊗ₜ coordT 0 x + jE ⊗ₜ coordT 1 x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e r =>
    rw [coordT_tmul, coordT_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    congr 1
    have := basisE.sum_repr e
    rw [Fin.sum_univ_two, basisE_zero, basisE_one] at this
    simpa [Module.Basis.coord_apply] using this.symm
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    conv_lhs => rw [hx, hy]
    abel

theorem coordT_mk (a b : R) :
    coordT 0 (incRR a + incL jE * incRR b) = a ∧ coordT 1 (incRR a + incL jE * incRR b) = b := by
  rw [← tmul_eq_incL_mul]
  change coordT 0 ((1 : 𝔽₉) ⊗ₜ a + jE ⊗ₜ b) = a ∧ coordT 1 ((1 : 𝔽₉) ⊗ₜ a + jE ⊗ₜ b) = b
  rw [map_add, map_add, coordT_tmul, coordT_tmul, coordT_tmul, coordT_tmul, ← basisE_zero,
    ← basisE_one, coord_basisE, coord_basisE, coord_basisE, coord_basisE]
  simp

/-- `a ⊗ 1 + i ⊗ b ∈ (𝔽_9 ⊗ R)ˣ` for `a² + b² = 1`, with inverse `a ⊗ 1 - i ⊗ b`. -/
def wPt (g : u1Sub R) : (𝔽₉ ⊗[𝔽₃] R)ˣ where
  val := incRR (u1A g) + incL (R := R) jE * incRR (u1B g)
  inv := incRR (u1A g) - incL (R := R) jE * incRR (u1B g)
  val_inv := by
    have h := congrArg (incRR (R := R)) (u1A_sq_add_u1B_sq g)
    rw [map_add, map_pow, map_pow, map_one] at h
    linear_combination h - incRR (u1B g) ^ 2 * incL_jE_sq (R := R)
  inv_val := by
    have h := congrArg (incRR (R := R)) (u1A_sq_add_u1B_sq g)
    rw [map_add, map_pow, map_pow, map_one] at h
    linear_combination h - incRR (u1B g) ^ 2 * incL_jE_sq (R := R)

theorem wPt_mul (g h : u1Sub R) : wPt (g * h) = wPt g * wPt h := by
  apply Units.ext
  change incRR (u1A (g * h)) + incL (R := R) jE * incRR (u1B (g * h)) =
    (incRR (u1A g) + incL (R := R) jE * incRR (u1B g)) *
      (incRR (u1A h) + incL (R := R) jE * incRR (u1B h))
  rw [u1A_mul, u1B_mul, map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
  linear_combination (-(incRR (u1B g) * incRR (u1B h))) * incL_jE_sq (R := R)

/-- The action of `σ ⊗ 1` on `𝔽_9 ⊗ R`. -/
abbrev galT (σ : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉) : 𝔽₉ ⊗[𝔽₃] R →ₐ[𝔽₃] 𝔽₉ ⊗[𝔽₃] R :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id 𝔽₃ R)

theorem galT_incRR (σ : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉) (r : R) : galT σ (incRR r) = incRR r := by
  change galT σ ((1 : 𝔽₉) ⊗ₜ r) = (1 : 𝔽₉) ⊗ₜ r
  rw [Algebra.TensorProduct.map_tmul, map_one]
  rfl

theorem galT_incL (σ : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉) (e : 𝔽₉) : galT σ (incL (R := R) e) = incL (σ e) := by
  change galT σ (e ⊗ₜ (1 : R)) = σ e ⊗ₜ (1 : R)
  rw [Algebra.TensorProduct.map_tmul]
  rfl

/-- The twisted Galois action of `σ` on `𝔾_m(𝔽_9 ⊗ R)` (`ρ = u1Rho`). -/
abbrev twistU1 (σ : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉) (R : CommAlgCat.{0} 𝔽₃) :=
  ((galoisTwist 𝔽₉ u1Rho ((gmPinning 𝔽₃).pinnedAut.subtype.comp (MonoidHom.id _)) σ).app R).hom

/-- `G(𝔽_9 ⊗ R)`, `G = 𝔾_m`. -/
abbrev PtsU1 (R : CommAlgCat.{0} 𝔽₃) :=
  ((MonoidalCategory.tensorLeft (CommAlgCat.of 𝔽₃ 𝔽₉) ⋙
    convPointsFunctor 𝔽₃ (AddMonoidAlgebra 𝔽₃ ℤ)).obj R)

theorem twistU1_eq (σ : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉) (R : CommAlgCat.{0} 𝔽₃) (P : PtsU1 R) :
    twistU1 σ R P = (((u1Rho σ : (gmPinning 𝔽₃).pinnedAut) :
      Aut (convPointsFunctor 𝔽₃ (AddMonoidAlgebra 𝔽₃ ℤ))).hom.app
        ((MonoidalCategory.tensorLeft (CommAlgCat.of 𝔽₃ 𝔽₉)).obj R)).hom
      (pointsMap 𝔽₃ (AddMonoidAlgebra 𝔽₃ ℤ) (galT σ) P) := rfl

theorem evalPt_twistU1_one (R : CommAlgCat.{0} 𝔽₃) (P : PtsU1 R) :
    evalPt 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (twistU1 1 R P) = evalPt 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) P := by
  rw [twistU1_eq, map_one]
  change evalPt 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (pointsMap 𝔽₃ _ (galT 1) P) = _
  refine (evalPt_pointsMap 𝔽₃ (galT 1) P).trans (Units.ext ?_)
  change galT 1 _ = _
  rw [show galT (R := R) 1 = AlgHom.id 𝔽₃ _ from Algebra.TensorProduct.ext' fun _ _ => rfl]
  rfl

theorem evalPt_twistU1 {σ : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉} (hσ : σ ≠ 1) (R : CommAlgCat.{0} 𝔽₃) (P : PtsU1 R) :
    evalPt 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (twistU1 σ R P) =
      (Units.map ((galT σ : 𝔽₉ ⊗[𝔽₃] R →ₐ[𝔽₃] 𝔽₉ ⊗[𝔽₃] R) : 𝔽₉ ⊗[𝔽₃] R →* 𝔽₉ ⊗[𝔽₃] R)
        (evalPt 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) P))⁻¹ := by
  rw [twistU1_eq, show u1Rho σ = gmInvPinned 𝔽₃ from
    orderTwoHom_apply card_gal_galoisField_three_two _ (gmInvPinned_mul_self 𝔽₃) hσ]
  change evalPt 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (invApp 𝔽₃ _ (pointsMap 𝔽₃ _ (galT σ) P)) = _
  rw [evalPt_invApp]
  exact congrArg Inv.inv (evalPt_pointsMap 𝔽₃ (galT σ) P)

theorem galT_wPt {σ : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉} (hσ : σ ≠ 1) (g : u1Sub R) :
    Units.map ((galT σ : 𝔽₉ ⊗[𝔽₃] R →ₐ[𝔽₃] 𝔽₉ ⊗[𝔽₃] R) : 𝔽₉ ⊗[𝔽₃] R →* 𝔽₉ ⊗[𝔽₃] R)
      (wPt g) = (wPt g)⁻¹ := by
  apply Units.ext
  change galT σ (incRR (u1A g) + incL (R := R) jE * incRR (u1B g)) =
    incRR (u1A g) - incL (R := R) jE * incRR (u1B g)
  rw [map_add, map_mul, galT_incRR, galT_incRR, galT_incL, gal_jE hσ, map_neg]
  ring

/-- `U(1)(R) → G^ρ(R)`, `[[a, -b], [b, a]] ↦ a ⊗ 1 + i ⊗ b`. -/
def u1FormApp (R : CommAlgCat.{0} 𝔽₃) :
    u1Sub R →* (quasiSplitForm 𝔽₉ (gmPinning 𝔽₃) u1Rho (MonoidHom.id _)).obj R where
  toFun g := ⟨ptEquiv 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (wPt g), Subgroup.mem_iInf.mpr fun σ => by
    change twistU1 σ R (ptEquiv 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (wPt g)) = ptEquiv 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (wPt g)
    apply (evalPt_bijective 𝔽₃ (𝔽₉ ⊗[𝔽₃] R)).1
    by_cases hσ : σ = 1
    · subst hσ
      exact evalPt_twistU1_one R _
    · refine (evalPt_twistU1 hσ R _).trans ?_
      rw [evalPt_ptEquiv, galT_wPt hσ, inv_inv]⟩
  map_one' := Subtype.ext (by
    change ptEquiv 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (wPt 1) = 1
    rw [show wPt (1 : u1Sub R) = 1 from Units.ext (by
      change incRR (u1A 1) + incL (R := R) jE * incRR (u1B 1) = 1
      rw [u1A_one, u1B_one, map_one, map_zero, mul_zero, add_zero]), map_one])
  map_mul' g h := Subtype.ext (by
    change ptEquiv 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (wPt (g * h)) = ptEquiv 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (wPt g) *
      ptEquiv 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) (wPt h)
    rw [wPt_mul, map_mul])

theorem val_u1FormApp (R : CommAlgCat.{0} 𝔽₃) (g : u1Sub R) :
    evalPt 𝔽₃ _ (u1FormApp R g).1 = wPt g := evalPt_ptEquiv 𝔽₃ _ _

theorem bijective_u1FormApp (R : CommAlgCat.{0} 𝔽₃) : Function.Bijective (u1FormApp R) := by
  refine ⟨fun g g' h => ?_, fun P => ?_⟩
  · have h1 := congrArg Units.val ((val_u1FormApp R g).symm.trans
      ((congrArg (fun x => evalPt 𝔽₃ _ (Subtype.val x)) h).trans (val_u1FormApp R g')))
    change incRR (u1A g) + incL (R := R) jE * incRR (u1B g) =
      incRR (u1A g') + incL (R := R) jE * incRR (u1B g') at h1
    exact u1_ext ((coordT_mk _ _).1.symm.trans ((congrArg (coordT 0) h1).trans (coordT_mk _ _).1))
      ((coordT_mk _ _).2.symm.trans ((congrArg (coordT 1) h1).trans (coordT_mk _ _).2))
  · obtain ⟨Q, hQ⟩ := P
    let w := evalPt 𝔽₃ (𝔽₉ ⊗[𝔽₃] R) Q
    have hw := decomp (w : 𝔽₉ ⊗[𝔽₃] R)
    obtain ⟨σ, hσ, -⟩ := (Nat.card_eq_two_iff' (1 : 𝔽₉ ≃ₐ[𝔽₃] 𝔽₉)).mp
      card_gal_galoisField_three_two
    have hfix : twistU1 σ R Q = Q := Subgroup.mem_iInf.mp hQ σ
    have h1 := (evalPt_twistU1 hσ R Q).symm.trans (congrArg (evalPt 𝔽₃ (𝔽₉ ⊗[𝔽₃] R)) hfix)
    rw [inv_eq_iff_eq_inv] at h1
    have h2 : galT σ (w : 𝔽₉ ⊗[𝔽₃] R) * w = 1 := by
      have := congrArg Units.val h1
      change galT σ (w : 𝔽₉ ⊗[𝔽₃] R) = ((w⁻¹ : (𝔽₉ ⊗[𝔽₃] R)ˣ) : _) at this
      rw [this, Units.inv_mul]
    rw [hw, map_add, map_mul, galT_incRR, galT_incRR, galT_incL, gal_jE hσ, map_neg] at h2
    have h3 : incRR (coordT 0 (w : 𝔽₉ ⊗[𝔽₃] R) ^ 2 + coordT 1 (w : 𝔽₉ ⊗[𝔽₃] R) ^ 2) +
        incL (R := R) jE * incRR 0 = incRR 1 + incL (R := R) jE * incRR 0 := by
      rw [map_add, map_pow, map_pow, map_zero, mul_zero, add_zero, add_zero, map_one]
      linear_combination h2 + incRR (coordT 1 (w : 𝔽₉ ⊗[𝔽₃] R)) ^ 2 * incL_jE_sq (R := R)
    have hab := (coordT_mk _ _).1.symm.trans ((congrArg (coordT 0) h3).trans (coordT_mk _ _).1)
    refine ⟨u1Mk _ _ hab, Subtype.ext ((evalPt_bijective 𝔽₃ _).1 ?_)⟩
    rw [show evalPt 𝔽₃ _ (u1FormApp R (u1Mk _ _ hab)).1 = _ from val_u1FormApp R _]
    apply Units.ext
    change incRR (u1A (u1Mk _ _ hab)) + incL (R := R) jE * incRR (u1B (u1Mk _ _ hab)) = (w : _)
    rw [u1A_u1Mk, u1B_u1Mk, ← hw]

/-- `U(1)` is the quasi-split form of the pinned split torus `𝔾_m` for `E = 𝔽_9`, `ρ = u1Rho`. -/
def u1FormIso : u1 𝔽₃ ≅ quasiSplitForm 𝔽₉ (gmPinning 𝔽₃) u1Rho (MonoidHom.id _) :=
  NatIso.ofComponents (fun R => (MulEquiv.ofBijective (u1FormApp R)
    (bijective_u1FormApp R)).toGrpIso) fun {R S} f => by
    ext g
    apply Subtype.ext
    apply (evalPt_bijective 𝔽₃ _).1
    change evalPt 𝔽₃ _ (u1FormApp S (u1Map f.hom.toRingHom g)).1 =
      evalPt 𝔽₃ _ (pointsMap 𝔽₃ _ (Algebra.TensorProduct.map (AlgHom.id 𝔽₃ 𝔽₉) f.hom)
        (u1FormApp R g).1)
    rw [val_u1FormApp]
    refine Eq.trans ?_ (evalPt_pointsMap 𝔽₃ (Algebra.TensorProduct.map (AlgHom.id 𝔽₃ 𝔽₉) f.hom)
      (u1FormApp R g).1).symm
    refine Eq.trans ?_ (congrArg (Units.map ((Algebra.TensorProduct.map (AlgHom.id 𝔽₃ 𝔽₉) f.hom :
      𝔽₉ ⊗[𝔽₃] R →ₐ[𝔽₃] 𝔽₉ ⊗[𝔽₃] S) : 𝔽₉ ⊗[𝔽₃] R →* 𝔽₉ ⊗[𝔽₃] S)) (val_u1FormApp R g)).symm
    apply Units.ext
    change incRR (f.hom (u1A g)) + incL (R := S) jE * incRR (f.hom (u1B g)) =
      Algebra.TensorProduct.map (AlgHom.id 𝔽₃ 𝔽₉) f.hom
        (incRR (u1A g) + incL (R := R) jE * incRR (u1B g))
    rw [map_add, map_mul]
    change (1 : 𝔽₉) ⊗ₜ[𝔽₃] f.hom (u1A g) + jE ⊗ₜ[𝔽₃] (1 : S) * (1 : 𝔽₉) ⊗ₜ[𝔽₃] f.hom (u1B g) =
      Algebra.TensorProduct.map (AlgHom.id 𝔽₃ 𝔽₉) f.hom ((1 : 𝔽₉) ⊗ₜ[𝔽₃] u1A g) +
        Algebra.TensorProduct.map (AlgHom.id 𝔽₃ 𝔽₉) f.hom (jE ⊗ₜ[𝔽₃] (1 : R)) *
          Algebra.TensorProduct.map (AlgHom.id 𝔽₃ 𝔽₉) f.hom ((1 : 𝔽₉) ⊗ₜ[𝔽₃] u1B g)
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul]
    simp only [AlgHom.id_apply, map_one]

end U1Form

end NT.Witnesses.RepresentationTheory.Endoscopy.KGroup

namespace NT.Witnesses.RepresentationTheory.Endoscopy.KGroup

open AlgebraicGroup AlgebraicGroup.KGroup.Sanity HopfAlgebra

/-- `-1` on the root datum `(ℤ, ℤ, ∅)` of `𝔾_m`: the `*`-action of the Frobenius for `U(1)`. -/
def negAut : (LGroupGeometricSanity.emptyPairing ℤ).Aut where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := by
    ext
    simp [LGroupGeometricSanity.emptyPairing]
  root_weightMap := funext fun i => i.elim
  coroot_coweightMap := funext fun i => i.elim
  bijective_weightMap := (LinearEquiv.neg ℤ (M := ℤ)).bijective
  bijective_coweightMap := (LinearEquiv.neg ℤ (M := ℤ)).bijective

theorem negAut_mul_self : negAut * negAut = 1 := by
  apply RootPairing.Equiv.weightHom_injective
  ext x
  simp [negAut]

/-- The `*`-action `μ : Gal(𝔽_9/𝔽_3) → Aut(ℤ, ℤ, ∅)` of `U(1)`, the Frobenius acting by `-1`. -/
def u1StarAction : (GaloisField 3 2 ≃ₐ[ZMod 3] GaloisField 3 2) →*
    (LGroupGeometricSanity.emptyPairing ℤ).Aut :=
  orderTwoHom card_gal_galoisField_three_two negAut negAut_mul_self

/-- The action of `Gal(𝔽_9/𝔽_3)` on `Ĝ = 𝔾_m` over `ℂ`, the Frobenius acting by inversion. -/
def u1DualAction : (GaloisField 3 2 ≃ₐ[ZMod 3] GaloisField 3 2) →*
    CategoryTheory.Aut (convPointsFunctor ℂ (AddMonoidAlgebra ℂ ℤ)) :=
  (gmPinning ℂ).pinnedAut.subtype.comp
    (orderTwoHom card_gal_galoisField_three_two (gmInvPinned ℂ) (gmInvPinned_mul_self ℂ))

theorem flip_coweight_apply (a : (LGroupGeometricSanity.emptyPairing ℤ).Aut) (x : ℤ) :
    ((RootPairing.Equiv.weightEquiv _ _ LGroupGeometricSanity.torusEquivFlip).toAddEquiv.trans
      ((RootPairing.Equiv.coweightEquiv _ _ a).toAddEquiv.trans
        (RootPairing.Equiv.weightEquiv _ _ LGroupGeometricSanity.torusEquivFlip).symm.toAddEquiv))
      x = a.coweightMap x :=
  (RootPairing.Equiv.weightEquiv _ _ LGroupGeometricSanity.torusEquivFlip).symm_apply_apply _

theorem isPinnedAut_of_apply_eq {k : Type} [Field k]
    {a : CategoryTheory.Aut (convPointsFunctor k (AddMonoidAlgebra k ℤ))} {φ ψ : ℤ ≃+ ℤ}
    (h : ∀ x, φ x = ψ x) (ha : (gmPinning k).IsPinnedAut a ψ) : (gmPinning k).IsPinnedAut a φ := by
  rwa [AddEquiv.ext h]

/-- `^L U(1) = ℂˣ ⋊ Gal(𝔽_9/𝔽_3)`: `Ĝ = 𝔾_m` over `ℂ`, the Frobenius acting by `z ↦ z⁻¹`. -/
def u1BasedLGroupDatum : RootPairing.BasedLGroupDatum (LGroupGeometricSanity.emptyPairing ℤ)
    (LGroupGeometricSanity.emptyBase ℤ) u1StarAction where
  Hopf := AddMonoidAlgebra ℂ ℤ
  dualGroup := LGroupGeometricSanity.splitTorus ℂ
  dualEquiv := LGroupGeometricSanity.torusEquivFlip
  pinning := gmPinning ℂ
  action := u1DualAction
  isPinnedAut σ := by
    by_cases hσ : σ = 1
    · subst hσ
      refine isPinnedAut_of_apply_eq (ψ := AddEquiv.refl ℤ) (fun x => ?_) ?_
      · refine (flip_coweight_apply (u1StarAction 1) x).trans ?_
        rw [map_one]
        rfl
      · rw [map_one]
        exact ⟨fun _ _ => rfl, Equiv.refl _, fun _ _ _ => rfl⟩
    · refine isPinnedAut_of_apply_eq (ψ := AddEquiv.neg ℤ) (fun x => ?_) ?_
      · refine (flip_coweight_apply (u1StarAction σ) x).trans ?_
        rw [u1StarAction, orderTwoHom_apply _ _ _ hσ]
        rfl
      · change (gmPinning ℂ).IsPinnedAut ((orderTwoHom card_gal_galoisField_three_two
          (gmInvPinned ℂ) (gmInvPinned_mul_self ℂ) σ : (gmPinning ℂ).pinnedAut) : _) _
        rw [orderTwoHom_apply _ _ _ hσ]
        exact isPinnedAut_gmInv ℂ
  action_rootPoint _ i := i.1.elim
  isOpen_ker := isOpen_discrete _
  isBased i := i.elim

/-- `μ(σ)` acts on `X = ℤ` as `ρ(σ⁻¹)`: both are trivial at `σ = 1` and `-1` (inversion) at the
Frobenius. -/
theorem isPinnedAut_u1StarAction (σ : GaloisField 3 2 ≃ₐ[ZMod 3] GaloisField 3 2) :
    (gmPinning (ZMod 3)).IsPinnedAut ((u1Rho σ⁻¹ : (gmPinning (ZMod 3)).pinnedAut) : _)
      (RootPairing.Equiv.weightEquiv _ _ (u1StarAction σ)).toAddEquiv := by
  by_cases hσ : σ = 1
  · subst hσ
    refine isPinnedAut_of_apply_eq (ψ := AddEquiv.refl ℤ) (fun x => ?_) ?_
    · change (u1StarAction 1).weightMap x = x
      rw [map_one]
      rfl
    · rw [inv_one, map_one]
      exact ⟨fun _ _ => rfl, Equiv.refl _, fun _ _ _ => rfl⟩
  · refine isPinnedAut_of_apply_eq (ψ := AddEquiv.neg ℤ) (fun x => ?_) ?_
    · change (u1StarAction σ).weightMap x = -x
      rw [u1StarAction, orderTwoHom_apply _ _ _ hσ]
      rfl
    · rw [u1Rho, orderTwoHom_apply _ _ _ (inv_ne_one.mpr hσ)]
      exact isPinnedAut_gmInv _

end NT.Witnesses.RepresentationTheory.Endoscopy.KGroup
