import Canon.AlgebraicGeometry.Group.Reductive
import Canon.AlgebraicGeometry.Group.Reductive.Sanity
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.MvPolynomial.Basic

open CategoryTheory Matrix

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Reductive

section SO3

variable (R : Type*) [CommRing R]

/-- `SO₃(R) = {g ∈ GL₃(R) | gᵀ g = 1, det g = 1}`. -/
def so3 : Subgroup (GL (Fin 3) R) where
  carrier := {g | (g : Matrix (Fin 3) (Fin 3) R)ᵀ * g = 1 ∧ (g : Matrix (Fin 3) (Fin 3) R).det = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, 
        ← Matrix.mul_assoc (a : Matrix (Fin 3) (Fin 3) R)ᵀ, ha.1, Matrix.one_mul, hb.1]
    · rw [Units.val_mul, Matrix.det_mul, ha.2, hb.2, one_mul]
  inv_mem' {a} ha := by
    have hinv : (↑a⁻¹ : Matrix (Fin 3) (Fin 3) R) = (a : Matrix (Fin 3) (Fin 3) R)ᵀ :=
      Units.inv_eq_of_mul_eq_one_left ha.1
    refine ⟨?_, ?_⟩
    · rw [hinv, Matrix.transpose_transpose]; exact mul_eq_one_comm.mp ha.1
    · rw [hinv, Matrix.det_transpose, ha.2]

variable {R}

/-- The element of `SO₃(R)` given by a matrix `M` with `MᵀM = 1`, `det M = 1`. -/
def so3Mk (M : Matrix (Fin 3) (Fin 3) R) (h : Mᵀ * M = 1) (hd : M.det = 1) : so3 R :=
  ⟨⟨M, Mᵀ, mul_eq_one_comm.mp h, h⟩, h, hd⟩

/-- The matrix of an element of `SO₃(R)`. -/
abbrev mat (g : so3 R) : Matrix (Fin 3) (Fin 3) R := ((g : GL (Fin 3) R) : Matrix _ _ R)

@[simp]
theorem mat_so3Mk (M : Matrix (Fin 3) (Fin 3) R) (h : Mᵀ * M = 1) (hd : M.det = 1) :
    mat (so3Mk M h hd) = M := rfl

theorem mat_transpose_mul (g : so3 R) : (mat g)ᵀ * mat g = 1 := g.2.1

theorem det_mat (g : so3 R) : (mat g).det = 1 := g.2.2

theorem so3_ext {g h : so3 R} (e : mat g = mat h) : g = h := Subtype.ext (Units.ext e)

/-- `SO₃(R) → SO₃(S)` induced by a ring map. -/
def so3Map {S : Type*} [CommRing S] (f : R →+* S) : so3 R →* so3 S :=
  ((Matrix.GeneralLinearGroup.map f).comp (so3 R).subtype).codRestrict (so3 S) fun g => by
    refine ⟨?_, ?_⟩
    · change (f.mapMatrix (mat g))ᵀ * f.mapMatrix (mat g) = 1
      rw [RingHom.mapMatrix_apply, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply,
        ← RingHom.mapMatrix_apply, ← map_mul, mat_transpose_mul, map_one]
    · change (f.mapMatrix (mat g)).det = 1
      rw [← RingHom.map_det, det_mat, map_one]

theorem mat_so3Map {S : Type*} [CommRing S] (f : R →+* S) (g : so3 R) :
    mat (so3Map f g) = (mat g).map f := rfl

end SO3

/-- The group scheme `SO₃` over `ℚ`, as a group functor. -/
def so3Functor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (so3 R)
  map f := GrpCat.ofHom (so3Map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => so3_ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => so3_ext rfl)

section Corep

open MvPolynomial

/-- The generic matrix `X = (x_ij)` over `ℚ[x_ij]`. -/
def genMat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Matrix.of fun i j => X (i, j)

/-- The ideal `(XᵀX - 1, det X - 1)` of `ℚ[x_ij]`. -/
def so3Ideal : Ideal (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Ideal.span (Set.range (fun p : Fin 3 × Fin 3 => (genMatᵀ * genMat - 1) p.1 p.2) ∪
    {genMat.det - 1})

/-- The coordinate ring `ℚ[x_ij] / (XᵀX - 1, det X - 1)` of `SO₃`. -/
abbrev so3Ring : Type := MvPolynomial (Fin 3 × Fin 3) ℚ ⧸ so3Ideal

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem map_genMat_relations (φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    (genMatᵀ * genMat - 1).map φ = (genMat.map φ)ᵀ * genMat.map φ - 1 := by
  have := map_sub φ.toRingHom.mapMatrix (genMatᵀ * genMat) 1
  rw [map_mul, map_one] at this
  simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using this

theorem so3Ideal_le_ker_iff (φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    so3Ideal ≤ RingHom.ker φ ↔
      (genMat.map φ)ᵀ * genMat.map φ = 1 ∧ (genMat.map φ).det = 1 := by
  have hd : φ (genMat.det - 1) = (genMat.map φ).det - 1 := by
    rw [map_sub, map_one]; exact congrArg (· - 1) (RingHom.map_det φ.toRingHom genMat)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero, ← map_genMat_relations]
      ext i j
      exact h (Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩))
    · rw [← sub_eq_zero, ← hd]
      exact h (Ideal.subset_span (Or.inr rfl))
  · rintro ⟨h1, h2⟩
    refine Ideal.span_le.mpr ?_
    rintro x (⟨p, rfl⟩ | hx)
    · change φ _ = 0
      have := congrFun (congrFun (map_genMat_relations φ) p.1) p.2
      rw [Matrix.map_apply, h1, sub_self] at this
      exact this
    · rw [Set.mem_singleton_iff.mp hx]
      change φ _ = 0
      rw [hd, h2, sub_self]

theorem so3Ideal_le_ker_comp (q : so3Ring →ₐ[ℚ] A) :
    so3Ideal ≤ RingHom.ker (q.comp (Ideal.Quotient.mkₐ ℚ so3Ideal)) := fun x hx => by
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- The point of `SO₃(A)` given by `q : ℚ[x_ij] / (XᵀX - 1, det X - 1) → A`. -/
def toSO3 (q : so3Ring →ₐ[ℚ] A) : so3 A :=
  so3Mk (genMat.map (q.comp (Ideal.Quotient.mkₐ ℚ so3Ideal)))
    ((so3Ideal_le_ker_iff _).mp (so3Ideal_le_ker_comp q)).1
    ((so3Ideal_le_ker_iff _).mp (so3Ideal_le_ker_comp q)).2

theorem mat_toSO3 (q : so3Ring →ₐ[ℚ] A) (i j : Fin 3) :
    mat (toSO3 q) i j = q (Ideal.Quotient.mk so3Ideal (X (i, j))) := rfl

theorem genMat_map_aeval (g : so3 A) :
    genMat.map (aeval fun p : Fin 3 × Fin 3 => mat g p.1 p.2) = mat g := by
  ext i j; simp [genMat]

/-- The map `ℚ[x_ij] / (XᵀX - 1, det X - 1) → A`, `x_ij ↦ g_ij`, of a point `g ∈ SO₃(A)`. -/
def ofSO3 (g : so3 A) : so3Ring →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ so3Ideal (aeval fun p => mat g p.1 p.2) fun _ hx =>
    (so3Ideal_le_ker_iff _).mpr (by rw [genMat_map_aeval]; exact ⟨mat_transpose_mul g, det_mat g⟩)
      hx

theorem ofSO3_mk (g : so3 A) (p : Fin 3 × Fin 3) :
    ofSO3 g (Ideal.Quotient.mk so3Ideal (X p)) = mat g p.1 p.2 :=
  aeval_X (fun p : Fin 3 × Fin 3 => mat g p.1 p.2) p

theorem ofSO3_toSO3 (q : so3Ring →ₐ[ℚ] A) : ofSO3 (toSO3 q) = q :=
  Ideal.Quotient.algHom_ext ℚ (MvPolynomial.algHom_ext fun p => by
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ofSO3_mk, mat_toSO3])

theorem toSO3_ofSO3 (g : so3 A) : toSO3 (ofSO3 g) = g :=
  so3_ext (by ext i j; rw [mat_toSO3, ofSO3_mk])

end Corep

/-- `SO₃` is affine: it is corepresented by `ℚ[x_ij] / (XᵀX - 1, det X - 1)`. -/
def so3CorepresentableBy :
    (so3Functor ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ so3Ring) where
  homEquiv :=
    { toFun := fun q => toSO3 q.hom
      invFun := fun g => CommAlgCat.ofHom (ofSO3 g)
      left_inv := fun q => CommAlgCat.hom_ext (ofSO3_toSO3 q.hom)
      right_inv := fun g => toSO3_ofSO3 g }
  homEquiv_comp _ _ := so3_ext rfl

instance : (so3Functor ⋙ forget GrpCat).IsCorepresentable :=
  so3CorepresentableBy.isCorepresentable

/-- A `ℚ`-algebra `R` has `2` invertible: `x + x = 0 → x = 0`. -/
theorem eq_zero_of_add_self {R : Type*} [CommRing R] [Algebra ℚ R] {x : R} (h : x + x = 0) :
    x = 0 := by
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [← one_mul x, ← h2, mul_assoc, two_mul, h, mul_zero]

/-- `SO₃(R)` has trivial centre for a `ℚ`-algebra `R`: an element commuting with
`diag(1, -1, -1)`, `diag(-1, 1, -1)` and the cyclic permutation matrix is `1`. -/
theorem so3_eq_one_of_commute {R : Type*} [CommRing R] [Algebra ℚ R] (g : so3 R)
    (hg : ∀ h : so3 R, Commute g h) : g = 1 := by
  let D₁ : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  let D₂ : Matrix (Fin 3) (Fin 3) R := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  let P : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  have hD₁ : D₁ᵀ * D₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hD₂ : D₂ᵀ * D₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hP : Pᵀ * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have dD₁ : D₁.det = 1 := by simp [D₁, Matrix.det_fin_three]
  have dD₂ : D₂.det = 1 := by simp [D₂, Matrix.det_fin_three]
  have dP : P.det = 1 := by simp [P, Matrix.det_fin_three]
  have key : ∀ (M : Matrix (Fin 3) (Fin 3) R) (hM : Mᵀ * M = 1) (hd : M.det = 1),
      mat g * M = M * mat g := fun M hM hd =>
    congrArg mat (hg (so3Mk M hM hd)).eq
  have e₁ := key D₁ hD₁ dD₁
  have e₂ := key D₂ hD₂ dD₂
  have e₃ := key P hP dP
  set a := mat g with ha
  have o := mat_transpose_mul g
  have d := det_mat g
  rw [← ha] at o d
  have t1 := congrFun (congrFun e₁ 0) 1
  have t2 := congrFun (congrFun e₁ 0) 2
  have t3 := congrFun (congrFun e₁ 1) 0
  have t4 := congrFun (congrFun e₁ 2) 0
  have t5 := congrFun (congrFun e₂ 1) 2
  have t6 := congrFun (congrFun e₂ 2) 1
  have t7 := congrFun (congrFun e₃ 1) 0
  have t8 := congrFun (congrFun e₃ 2) 1
  have t9 := congrFun (congrFun o 0) 0
  simp [D₁, D₂, P, Matrix.mul_apply, Fin.sum_univ_three] at t1 t2 t3 t4 t5 t6 t7 t8 t9
  rw [Matrix.det_fin_three] at d
  have z01 : a 0 1 = 0 := eq_zero_of_add_self (by linear_combination -t1)
  have z02 : a 0 2 = 0 := eq_zero_of_add_self (by linear_combination -t2)
  have z10 : a 1 0 = 0 := eq_zero_of_add_self (by linear_combination t3)
  have z20 : a 2 0 = 0 := eq_zero_of_add_self (by linear_combination t4)
  have z12 : a 1 2 = 0 := eq_zero_of_add_self (by linear_combination -t5)
  have z21 : a 2 1 = 0 := eq_zero_of_add_self (by linear_combination t6)
  simp only [z01, z02, z10, z20, z12, z21, mul_zero, zero_mul, sub_zero, add_zero] at d t9
  rw [t8, t7] at d
  have h00 : a 0 0 = 1 := by linear_combination d - a 0 0 * t9
  have h11 : a 1 1 = 1 := t7.trans h00
  have h22 : a 2 2 = 1 := t8.trans h11
  refine so3_ext ?_
  change a = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z01, z02, z10, z20, z12, z21, h00, h11, h22]

/-- The reductive group `𝔾_m × SO₃` over `ℚ` (`≅ GO₃`, the orthogonal similitudes of `x² + y² + z²`,
via `(t, g) ↦ t g`), as a group functor `R ↦ Rˣ × SO₃(R)`. -/
def gmSO3Functor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Rˣ × so3 R)
  map f := GrpCat.ofHom
    ((Units.map f.hom.toRingHom.toMonoidHom).prodMap (so3Map f.hom.toRingHom))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Prod.ext (Units.ext rfl) (so3_ext rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Prod.ext (Units.ext rfl) (so3_ext rfl))

/-- The projection `π : 𝔾_m × SO₃ → SO₃`, `(t, g) ↦ g`. -/
def gmSO3Proj : gmSO3Functor ⟶ so3Functor where
  app R := GrpCat.ofHom (MonoidHom.snd _ _)

/-- MODEL of `IsAdjointQuotient`: `(𝔾_m × SO₃)^ad = SO₃` (`GO₃^ad = PGO₃ = SO₃ ≅ PGL₂`) over `ℚ`.
`π : 𝔾_m × SO₃ → SO₃` has kernel `𝔾_m × 1`, which is the centre (`SO₃` has trivial centre in
characteristic `≠ 2`); `SO₃` is affine (`so3CorepresentableBy`); `π` is split surjective. -/
theorem isAdjointQuotient_gmSO3Proj : AlgebraicGroup.IsAdjointQuotient gmSO3Proj where
  corepresentable := inferInstance
  ker_eq_center R := by
    ext x
    change x.2 = 1 ↔ _
    constructor
    · intro hx
      refine ⟨trivial, fun S f h _ => ?_⟩
      have e : (gmSO3Functor.map f).hom x = (Units.map f.hom.toRingHom.toMonoidHom x.1, 1) :=
        Prod.ext rfl (by change so3Map _ x.2 = 1; rw [hx, map_one])
      rw [e]
      exact Prod.ext (mul_comm _ _)
        (by change (1 : so3 S) * h.2 = h.2 * 1; rw [one_mul, mul_one])
    · rintro ⟨-, hc⟩
      refine so3_eq_one_of_commute x.2 fun h => ?_
      have e := congrArg Prod.snd (hc R (𝟙 R) (1, h) trivial).eq
      have hid : so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom x.2 = x.2 := so3_ext rfl
      change so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom x.2 * h =
        h * so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom x.2 at e
      rwa [hid] at e
  locally_surjective R g' := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, (1, g'), rfl⟩

/-- `SO₃` is its own adjoint group (`π = id`): its centre is trivial over `ℚ`. -/
theorem isAdjointQuotient_so3_id : AlgebraicGroup.IsAdjointQuotient (𝟙 so3Functor) where
  corepresentable := inferInstance
  ker_eq_center R := by
    ext g
    rw [MonoidHom.mem_ker]
    change g = 1 ↔ _
    constructor
    · rintro rfl; exact (AlgebraicGroup.center so3Functor R).one_mem
    · rintro ⟨-, hc⟩
      refine so3_eq_one_of_commute g fun h => ?_
      have e := (hc R (𝟙 R) h trivial).eq
      have hid : so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g = g := so3_ext rfl
      change so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g * h =
        h * so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g at e
      rwa [hid] at e
  locally_surjective R g' := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, g', rfl⟩

/-- A model of `SplitTorusRep`: `U₁` acting on `ℝ²` by rotation through `θ`,
diagonalised over `ℂ` — the split torus `𝔾_m = Spec ℂ[ℤ]` acting on `ℂ²` by `z ↦ diag(z, z⁻¹)`,
i.e. the `ℂ[z^±]`-comodule with `e₁ ↦ z ⊗ e₁`, `e₂ ↦ z⁻¹ ⊗ e₂`. -/
def rotationRep : AlgebraicTorus.SplitTorusRep ℂ ℤ (Fin 2 → ℂ) :=
  AlgebraicTorus.SplitTorusRep.diagRep ![1, -1]

/-- In `rotationRep`, the characters `z` and `z⁻¹` occur and the trivial character does not. -/
theorem rotationRep_occurs :
    rotationRep.Occurs 1 ∧ rotationRep.Occurs (-1) ∧ ¬ rotationRep.Occurs 0 :=
  AlgebraicTorus.SplitTorusRep.occurs_rotation one_ne_zero

end NT.Witnesses.AlgebraicGeometry.Group.Reductive

