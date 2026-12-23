/-
Milnor's torsion of a based cochain complex of real vector spaces.
-/
import Canon.Lemmas.Torsion.Milnor.Determinants
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Milnor's torsion of a based cochain complex

Let `C` be a bounded cochain complex of real vector spaces with bases `c q` of the spaces `C^q`
and bases `h q` of its cohomology.  Its torsion, in Milnor's sense, is the element of the line
`⊗_q (det H^q(C)) ^ ((-1) ^ q)` that corresponds to the volume elements of the bases `c q`.  Up to
the sign it is a positive number `t` times the element given by the bases `h q`.

* `Torsion.IsMilnorTorsion C c h t`: the number `t`, computed from vectors `b q` whose coboundaries
  are bases of the spaces of coboundaries and from cocycles `z q` in the classes `h q`.
* `Torsion.isMilnorTorsion_iff`: the number `t` is the product of Ray and Singer, for the harmonic
  cocycles in the classes `h q`; in particular it does not depend on the choices of `b` and `z`.
* `Torsion.exists_harmonic_cycles`: every class has a harmonic representative.
-/

open CategoryTheory Matrix

noncomputable section

namespace Torsion

universe v

variable (C : CochainComplex (ModuleCat.{v} ℝ) ℕ)

section Cohomology

/-- A cocycle has the class zero exactly when it is a coboundary. -/
theorem cohomologyπ_eq_zero_iff (q : ℕ) (z : C.cycles q) :
    C.homologyπ q z = 0 ↔ ∃ w, C.d (q - 1) q w = C.iCycles q z := by
  have hp : (ComplexShape.up ℕ).prev q = q - 1 := by
    cases q with
    | zero => exact CochainComplex.prev_nat_zero
    | succ q => exact CochainComplex.prev_nat_succ q
  have hex : (ShortComplex.mk (C.toCycles (q - 1) q) (C.homologyπ q)
      (C.toCycles_comp_homologyπ (q - 1) q)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (q - 1) q hp)
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have hti : ∀ x, C.iCycles q (C.toCycles (q - 1) q x) = C.d (q - 1) q x := fun x =>
    ConcreteCategory.congr_hom (C.toCycles_i (q - 1) q) x
  refine ⟨fun hz => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hex z hz
    exact ⟨x, (hti x).symm⟩
  · rintro ⟨x, hx⟩
    rw [show z = C.toCycles (q - 1) q x from
      (ModuleCat.mono_iff_injective (C.iCycles q)).1 inferInstance (hx.symm.trans (hti x).symm)]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (q - 1) q) x

/-- A cochain with coboundary zero is a cocycle. -/
theorem exists_cocycle_of_d_eq_zero {q : ℕ} {x : C.X q} (hx : C.d q (q + 1) x = 0) :
    ∃ z : C.cycles q, C.iCycles q z = x := by
  let k : ModuleCat.of ℝ (LinearMap.ker (C.d q (q + 1)).hom) ⟶ C.X q :=
    ModuleCat.ofHom (LinearMap.ker (C.d q (q + 1)).hom).subtype
  have hk : k ≫ C.d q (q + 1) = 0 := by
    ext ⟨y, hy⟩
    simpa [k] using hy
  exact ⟨C.liftCycles k (q + 1) (CochainComplex.next ℕ q) hk ⟨x, hx⟩,
    ConcreteCategory.congr_hom (C.liftCycles_i k (q + 1) (CochainComplex.next ℕ q) hk) ⟨x, hx⟩⟩

end Cohomology

variable {ι κ : ℕ → Type*} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)]

/-- The vectors `d b_q`, `z_q`, `b_{q+1}` of `C^q`, for vectors `b q` of `C^{q-1}` and cocycles
`z q` of degree `q`. -/
def cochainFamily {r : ℕ → ℕ} (b : ∀ q, Fin (r q) → C.X (q - 1)) (z : ∀ q, κ q → C.cycles q)
    (q : ℕ) : (Fin (r q) ⊕ κ q) ⊕ Fin (r (q + 1)) → C.X q :=
  Sum.elim (Sum.elim (fun j => C.d (q - 1) q (b q j)) fun j => C.iCycles q (z q j)) (b (q + 1))

/-- The positive number `t` is **Milnor's torsion**, up to the sign, of the cochain complex `C` of
real vector spaces with the bases `c q` of the spaces `C^q`, read in the bases `h q` of its
cohomology.

There are vectors `b q` of `C^{q-1}` whose coboundaries are a basis of the image of the coboundary
in `C^q`, and cocycles `z q` in the classes `h q`.  Then `d b_q`, `z_q`, `b_{q+1}`, in any order,
are a basis of `C^q`, and `t` is the product over the degrees of the
`|[d b_q, z_q, b_{q+1} / c_q]| ^ ((-1) ^ (q + 1))`, where `[v / c]` is the determinant of the
vectors `v` in the basis `c`.  With these exponents, which are those of `Torsion.torsion`, the
element `⊗_q (c_q 1 ∧ c_q 2 ∧ ⋯) ^ ((-1) ^ q)` corresponds to
`± t • ⊗_q (h_q 1 ∧ h_q 2 ∧ ⋯) ^ ((-1) ^ q)`. -/
def IsMilnorTorsion (c : ∀ q, Module.Basis (ι q) ℝ (C.X q))
    (h : ∀ q, Module.Basis (κ q) ℝ (C.homology q)) (t : ℝ) : Prop :=
  ∃ (m : ℕ) (r : ℕ → ℕ) (b : ∀ q, Fin (r q) → C.X (q - 1)) (z : ∀ q, κ q → C.cycles q)
    (e : ∀ q, ι q ≃ (Fin (r q) ⊕ κ q) ⊕ Fin (r (q + 1))),
    (∀ q, m ≤ q → Subsingleton (C.X q)) ∧
    (∀ q, LinearIndependent ℝ fun j => C.d (q - 1) q (b q j)) ∧
    (∀ q, LinearMap.range (C.d (q - 1) q).hom ≤
      Submodule.span ℝ (Set.range fun j => C.d (q - 1) q (b q j))) ∧
    (∀ q j, C.homologyπ q (z q j) = h q j) ∧
    t = ∏ q ∈ Finset.range m, |(c q).det (cochainFamily C b z q ∘ e q)| ^ ((-1 : ℤ) ^ (q + 1))

section Formula

variable {C} {c : ∀ q, Module.Basis (ι q) ℝ (C.X q)} {D : ∀ p q, Matrix (ι p) (ι q) ℝ}
  (hD : ∀ p q x, (c p).equivFun (C.d q p x) = D p q *ᵥ (c q).equivFun x)

section

omit [∀ q, DecidableEq (ι q)]

include hD in
/-- The matrices of the coboundaries compose to zero. -/
theorem mul_eq_zero_of_cochainComplex (q : ℕ) : D (q + 1) q * D q (q - 1) = 0 := by
  classical
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨y, rfl⟩ := (c (q - 1)).equivFun.surjective x
  rw [← Matrix.mulVec_mulVec, ← hD, ← hD, Matrix.zero_mulVec,
    show C.d q (q + 1) (C.d (q - 1) q y) = 0 from
      ConcreteCategory.congr_hom (C.d_comp_d (q - 1) q (q + 1)) y, map_zero]

include hD in
/-- There is no coboundary from degree zero to degree zero. -/
theorem eq_zero_of_cochainComplex : D 0 0 = 0 := by
  classical
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨y, rfl⟩ := (c 0).equivFun.surjective x
  rw [← hD, Matrix.zero_mulVec, C.shape 0 0 (by simp)]
  exact map_zero _

variable {Z : ∀ q, Matrix (ι q) (κ q) ℝ} {ζ : ∀ q, κ q → C.cycles q}
  (hζZ : ∀ q j, (c q).equivFun (C.iCycles q (ζ q j)) = fun i => Z q i j)

include hD hζZ in
/-- The coordinates of cocycles are killed by the matrix of the coboundary. -/
theorem mul_eq_zero_of_cycles (q : ℕ) : D (q + 1) q * Z q = 0 := by
  ext i j
  have h := hD (q + 1) q (C.iCycles q (ζ q j))
  rw [show C.d q (q + 1) (C.iCycles q (ζ q j)) = 0 from
    ConcreteCategory.congr_hom (C.iCycles_d q (q + 1)) (ζ q j), map_zero, hζZ] at h
  exact (congrFun h i).symm

variable [∀ q, Fintype (κ q)]

include hζZ in
/-- A combination of cocycles, in coordinates. -/
theorem equivFun_iCycles_sum (q : ℕ) (a : κ q → ℝ) :
    (c q).equivFun (C.iCycles q (∑ j, a j • ζ q j)) = Z q *ᵥ a := by
  rw [map_sum, map_sum]
  funext i
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, hζZ, smul_eq_mul, mul_comm]

end

variable [∀ q, Fintype (κ q)] {h : ∀ q, Module.Basis (κ q) ℝ (C.homology q)}
  {Z : ∀ q, Matrix (ι q) (κ q) ℝ} {ζ : ∀ q, κ q → C.cycles q}
  (hζ : ∀ q j, C.homologyπ q (ζ q j) = h q j)
  (hζZ : ∀ q j, (c q).equivFun (C.iCycles q (ζ q j)) = fun i => Z q i j)

omit [∀ q, DecidableEq (ι q)] in
include hD hζ hζZ in
/-- A vector killed by the matrix of the coboundary is a combination of cocycles that represent a
basis of the cohomology and of coboundaries. -/
theorem exists_eq_mulVec_add (q : ℕ) (v : ι q → ℝ) (hv : D (q + 1) q *ᵥ v = 0) :
    ∃ a y, v = Z q *ᵥ a + D q (q - 1) *ᵥ y := by
  obtain ⟨x, rfl⟩ := (c q).equivFun.surjective v
  have hx : C.d q (q + 1) x = 0 := by
    apply (c (q + 1)).equivFun.injective
    rw [hD, hv, map_zero]
  obtain ⟨z, rfl⟩ := exists_cocycle_of_d_eq_zero C hx
  have h1 : C.homologyπ q (z - ∑ j, (h q).equivFun (C.homologyπ q z) j • ζ q j) = 0 := by
    rw [map_sub, map_sum]
    simp only [map_smul, hζ]
    rw [(h q).sum_equivFun, sub_self]
  obtain ⟨w, hw⟩ := (cohomologyπ_eq_zero_iff C q _).1 h1
  refine ⟨(h q).equivFun (C.homologyπ q z), (c (q - 1)).equivFun w, ?_⟩
  rw [← hD, hw, ← equivFun_iCycles_sum hζZ, map_sub, map_sub, add_sub_cancel]

variable [∀ q, DecidableEq (κ q)]

omit [∀ q, DecidableEq (ι q)] in
include hζ hζZ in
/-- The Gram determinant of cocycles that represent a basis of the cohomology is not zero. -/
theorem det_transpose_mul_self_ne_zero (q : ℕ) : ((Z q)ᵀ * Z q).det ≠ 0 := by
  have hinj : Function.Injective (Z q).mulVec := by
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin (Z q))).2 fun a ha => ?_
    have h1 : ∑ j, a j • ζ q j = 0 := by
      apply (ModuleCat.mono_iff_injective (C.iCycles q)).1 inferInstance
      apply (c q).equivFun.injective
      rw [equivFun_iCycles_sum hζZ, map_zero, map_zero]
      exact ha
    have h2 := congrArg (C.homologyπ q) h1
    rw [map_sum, map_zero] at h2
    simp only [map_smul, hζ] at h2
    exact funext fun j => Fintype.linearIndependent_iff.1 (h q).linearIndependent a h2 j
  have := Matrix.PosDef.conjTranspose_mul_self (Z q) hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact this.det_pos.ne'

omit [∀ q, DecidableEq (κ q)] in
include hD hζ hζZ in
/-- The Laplacian, corrected by cocycles that represent a basis of the cohomology, is
invertible. -/
theorem det_laplacian_add_ne_zero (q : ℕ) :
    ((D (q + 1) q)ᵀ * D (q + 1) q + D q (q - 1) * (D q (q - 1))ᵀ + Z q * (Z q)ᵀ).det ≠ 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv0, hv⟩
  apply hv0
  rw [add_assoc, show D q (q - 1) * (D q (q - 1))ᵀ + Z q * (Z q)ᵀ =
    fromCols (D q (q - 1)) (Z q) * (fromCols (D q (q - 1)) (Z q))ᵀ by
      rw [transpose_fromCols, fromCols_mul_fromRows]] at hv
  obtain ⟨h1, h2⟩ := mulVec_eq_zero_of_laplacian_mulVec_eq_zero _ _ v hv
  rw [transpose_fromCols, fromRows_mulVec] at h2
  have h3 : (D q (q - 1))ᵀ *ᵥ v = 0 := funext fun i => congrFun h2 (Sum.inl i)
  have h4 : (Z q)ᵀ *ᵥ v = 0 := funext fun i => congrFun h2 (Sum.inr i)
  obtain ⟨a, y, hay⟩ := exists_eq_mulVec_add hD hζ hζZ q v h1
  refine dotProduct_self_eq_zero.1 ?_
  nth_rw 2 [hay]
  rw [dotProduct_add, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose,
    h3, h4, zero_dotProduct, zero_dotProduct, add_zero]

include hD hζ hζZ in
/-- The product of Ray and Singer is the alternating product of determinants in the definition of
Milnor's torsion, whatever the choices of the vectors `b` and of the cocycles `z`. -/
theorem prod_raySingerFactor_eq (hZ : ∀ q, (D q (q - 1))ᵀ * Z q = 0) {m : ℕ} {r : ℕ → ℕ}
    {b : ∀ q, Fin (r q) → C.X (q - 1)} {z : ∀ q, κ q → C.cycles q}
    (e : ∀ q, ι q ≃ (Fin (r q) ⊕ κ q) ⊕ Fin (r (q + 1))) (hm : Subsingleton (C.X m))
    (h1 : ∀ q, LinearIndependent ℝ fun j => C.d (q - 1) q (b q j))
    (h2 : ∀ q, LinearMap.range (C.d (q - 1) q).hom ≤
      Submodule.span ℝ (Set.range fun j => C.d (q - 1) q (b q j)))
    (h3 : ∀ q j, C.homologyπ q (z q j) = h q j) :
    ∏ q ∈ Finset.range m, raySingerFactor D Z q =
      ∏ q ∈ Finset.range m, |(c q).det (cochainFamily C b z q ∘ e q)| ^ ((-1 : ℤ) ^ (q + 1)) := by
  -- the vectors in coordinates
  let w : ∀ q, Matrix (ι (q - 1)) (Fin (r q)) ℝ := fun q i j => (c (q - 1)).equivFun (b q j) i
  let y : ∀ q, Matrix (ι q) (κ q) ℝ := fun q i j => (c q).equivFun (C.iCycles q (z q j)) i
  have hw : ∀ q i j, (D q (q - 1) * w q) i j = (c q).equivFun (C.d (q - 1) q (b q j)) i :=
    fun q i j => (congrFun (hD q (q - 1) (b q j)) i).symm
  have hwa : ∀ q (a : Fin (r q) → ℝ), (D q (q - 1) * w q) *ᵥ a =
      (c q).equivFun (∑ j, a j • C.d (q - 1) q (b q j)) := by
    intro q a
    rw [map_sum]
    funext i
    rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hinj : ∀ q, Function.Injective (D q (q - 1) * w q).mulVec := by
    intro q
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin (D q (q - 1) * w q))).2 fun a ha => ?_
    have h4 : ∑ j, a j • C.d (q - 1) q (b q j) = 0 := by
      apply (c q).equivFun.injective
      rw [← hwa, map_zero]
      exact ha
    exact funext fun j => Fintype.linearIndependent_iff.1 (h1 q) a h4 j
  have hspan : ∀ q, ∃ R : Matrix (Fin (r q)) (ι (q - 1)) ℝ,
      D q (q - 1) * w q * R = D q (q - 1) := by
    intro q
    have h4 : ∀ i : ι (q - 1), ∃ a : Fin (r q) → ℝ,
        ∑ j, a j • C.d (q - 1) q (b q j) = C.d (q - 1) q (c (q - 1) i) := fun i =>
      (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h2 q ⟨c (q - 1) i, rfl⟩)
    choose R hR using h4
    refine ⟨Matrix.of fun j i => R i j, ?_⟩
    ext x i
    have h5 : (D q (q - 1) * w q * Matrix.of fun j i => R i j) x i =
        ((D q (q - 1) * w q) *ᵥ R i) x := rfl
    rw [h5, hwa, hR, hD]
    simp [Module.Basis.equivFun_self, Matrix.mulVec, dotProduct]
  have hyZ : ∀ q, ∃ u : Matrix (ι (q - 1)) (κ q) ℝ, y q = Z q + D q (q - 1) * u := by
    intro q
    have h4 : ∀ j, ∃ u, C.d (q - 1) q u = C.iCycles q (z q j - ζ q j) := fun j =>
      (cohomologyπ_eq_zero_iff C q _).1 (by rw [map_sub, h3, hζ, sub_self])
    choose u hu using h4
    refine ⟨Matrix.of fun i j => (c (q - 1)).equivFun (u j) i, ?_⟩
    ext i j
    have h5 := congrFun (hD q (q - 1) (u j)) i
    rw [hu, map_sub, map_sub, hζZ] at h5
    rw [Matrix.add_apply, eq_comm, ← eq_sub_iff_add_eq']
    exact h5.symm
  have hempty : IsEmpty (ι m) := ⟨fun i => (c m).ne_zero i (Subsingleton.elim _ _)⟩
  rw [prod_raySingerFactor_eq_prod_abs_det (eq_zero_of_cochainComplex hD)
    (mul_eq_zero_of_cochainComplex hD) (mul_eq_zero_of_cycles hD hζZ) hZ
    (det_laplacian_add_ne_zero hD hζ hζZ) (det_transpose_mul_self_ne_zero hζ hζZ) hinj hspan hyZ e
    hempty]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Module.Basis.det_apply]
  congr 3
  ext i j
  rw [Module.Basis.toMatrix_apply, Function.comp_apply, submatrix_apply, id_eq]
  rcases e q j with (j | j) | j
  · exact hw q i j
  · rfl
  · rfl

include hζ hζZ in
/-- In a degree without cochains the factor of Ray and Singer is one. -/
theorem raySingerFactor_eq_one {q : ℕ} (hq : Subsingleton (C.X q)) :
    raySingerFactor D Z q = 1 := by
  have h1 : IsEmpty (ι q) := ⟨fun i => (c q).ne_zero i (Subsingleton.elim _ _)⟩
  have h2 : IsEmpty (κ q) := ⟨fun j => det_transpose_mul_self_ne_zero hζ hζZ q
    (det_eq_zero_of_row_eq_zero j fun i => by simp [mul_apply])⟩
  rw [raySingerFactor, det_isEmpty, det_isEmpty, Real.one_rpow, Real.one_rpow, one_mul]

include hζ hζZ in
/-- The product of Ray and Singer does not depend on how far it runs. -/
theorem prod_raySingerFactor_range {m n : ℕ} (hm : ∀ q, m ≤ q → Subsingleton (C.X q))
    (hn : ∀ q, n ≤ q → Subsingleton (C.X q)) :
    ∏ q ∈ Finset.range m, raySingerFactor D Z q = ∏ q ∈ Finset.range n, raySingerFactor D Z q := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this hn hm (le_of_not_ge hmn)).symm
  refine Finset.prod_subset (Finset.range_subset_range.2 hmn) fun q _ hq => ?_
  exact raySingerFactor_eq_one hζ hζZ (hm q (by simpa using hq))

include hD hζ hζZ in
/-- **Milnor's torsion in the form of Ray and Singer.**  Let `D` be the matrices of the coboundaries
in the bases `c`, and let the columns of `Z q` be the coordinates of cocycles in the classes `h q`
that are orthogonal to the coboundaries.  Milnor's torsion of the based complex exists and is the
product of Ray and Singer. -/
theorem isMilnorTorsion_iff (hZ : ∀ q, (D q (q - 1))ᵀ * Z q = 0) {m : ℕ}
    (hm : ∀ q, m ≤ q → Subsingleton (C.X q)) (t : ℝ) :
    IsMilnorTorsion C c h t ↔ t = ∏ q ∈ Finset.range m, raySingerFactor D Z q := by
  constructor
  · rintro ⟨n, r, b, z, e, hn, h1, h2, h3, rfl⟩
    rw [← prod_raySingerFactor_eq hD hζ hζZ hZ e (hn n le_rfl) h1 h2 h3,
      prod_raySingerFactor_range hζ hζZ hm hn]
  · rintro rfl
    -- vectors whose coboundaries are a basis
    choose r B hB1 hB2 hB3 using fun q => exists_orthonormal_columns (D q (q - 1))
    have key := fun q => exists_inverse_and_det_laplacian (mul_eq_zero_of_cochainComplex hD q)
      (mul_eq_zero_of_cycles hD hζZ q) (hZ q) (det_laplacian_add_ne_zero hD hζ hζZ q)
      (det_transpose_mul_self_ne_zero hζ hζZ q) (hB1 q) (hB2 q) (hB3 q) (hB1 (q + 1)) (hB2 (q + 1))
      (hB3 (q + 1))
    choose X hX hX' using fun q => (key q).2.2.1
    let b : ∀ q, Fin (r q) → C.X (q - 1) := fun q j =>
      (c (q - 1)).equivFun.symm fun i => B q i j
    have hb : ∀ q (a : Fin (r q) → ℝ), (c q).equivFun (∑ j, a j • C.d (q - 1) q (b q j)) =
        (D q (q - 1) * B q) *ᵥ a := by
      intro q a
      rw [map_sum]
      funext i
      rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hD, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have h1 : ∀ q, LinearIndependent ℝ fun j => C.d (q - 1) q (b q j) := by
      intro q
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have h4 : (D q (q - 1) * B q) *ᵥ a = 0 := by rw [← hb, ha, map_zero]
      have h5 : ((D q (q - 1) * B q)ᵀ * (D q (q - 1) * B q)) *ᵥ a = 0 := by
        rw [← Matrix.mulVec_mulVec, h4, Matrix.mulVec_zero]
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (key q).1 h5)
    have h2 : ∀ q, LinearMap.range (C.d (q - 1) q).hom ≤
        Submodule.span ℝ (Set.range fun j => C.d (q - 1) q (b q j)) := by
      rintro q _ ⟨x, rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
        ⟨(B q)ᵀ *ᵥ (c (q - 1)).equivFun x, (c q).equivFun.injective ?_⟩
      rw [hb, Matrix.mulVec_mulVec, Matrix.mul_assoc, hB2]
      exact (hD q (q - 1) x).symm
    have e := fun q => indexEquivOfInv (hX' q) (hX q)
    exact ⟨m, r, b, ζ, e, hm, h1, h2, hζ,
      prod_raySingerFactor_eq hD hζ hζZ hZ e (hm m le_rfl) h1 h2 hζ⟩

omit [∀ q, Fintype (κ q)] [∀ q, DecidableEq (κ q)] in
variable (h) in
include hD in
/-- **Harmonic representatives.**  The classes of a basis of the cohomology have representatives
that are orthogonal to the coboundaries. -/
theorem exists_harmonic_cycles : ∃ (Z : ∀ q, Matrix (ι q) (κ q) ℝ) (ζ : ∀ q, κ q → C.cycles q),
    (∀ q j, C.homologyπ q (ζ q j) = h q j) ∧
      (∀ q j, (c q).equivFun (C.iCycles q (ζ q j)) = fun i => Z q i j) ∧
        ∀ q, (D q (q - 1))ᵀ * Z q = 0 := by
  choose ξ hξ using fun q j =>
    (ModuleCat.epi_iff_surjective (C.homologyπ q)).1 inferInstance (h q j)
  choose r B hB1 hB2 hB3 using fun q => exists_orthonormal_columns (D q (q - 1))
  let E : ∀ q, Matrix (ι q) (Fin (r q)) ℝ := fun q => D q (q - 1) * B q
  have hE : ∀ q, IsUnit ((E q)ᵀ * E q).det := by
    intro q
    have hinj : Function.Injective (E q).mulVec := by
      refine (injective_iff_map_eq_zero (Matrix.mulVecLin (E q))).2 fun y hy => ?_
      have h1 := hB3 q (B q *ᵥ y) (by rw [Matrix.mulVec_mulVec]; exact hy)
      rwa [Matrix.mulVec_mulVec, hB1, Matrix.one_mulVec] at h1
    have := Matrix.PosDef.conjTranspose_mul_self (E q) hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact isUnit_iff_ne_zero.2 this.det_pos.ne'
  let x : ∀ q, Matrix (ι q) (κ q) ℝ := fun q i j => (c q).equivFun (C.iCycles q (ξ q j)) i
  let u : ∀ q, Matrix (ι (q - 1)) (κ q) ℝ := fun q => B q * (((E q)ᵀ * E q)⁻¹ * ((E q)ᵀ * x q))
  let y : ∀ q, κ q → C.X (q - 1) := fun q j => (c (q - 1)).equivFun.symm fun i => u q i j
  refine ⟨fun q => x q - D q (q - 1) * u q, fun q j => ξ q j - C.toCycles (q - 1) q (y q j),
    fun q j => ?_, fun q j => ?_, fun q => ?_⟩
  · rw [map_sub, hξ, show C.homologyπ q (C.toCycles (q - 1) q (y q j)) = 0 from
      ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (q - 1) q) (y q j), sub_zero]
  · rw [map_sub, map_sub, show C.iCycles q (C.toCycles (q - 1) q (y q j)) = C.d (q - 1) q (y q j)
      from ConcreteCategory.congr_hom (C.toCycles_i (q - 1) q) (y q j), hD,
      LinearEquiv.apply_symm_apply]
    rfl
  · have h1 : (E q)ᵀ * (x q - D q (q - 1) * u q) = 0 := by
      have h2 : D q (q - 1) * u q = E q * (((E q)ᵀ * E q)⁻¹ * ((E q)ᵀ * x q)) := by
        simp only [u, E, Matrix.mul_assoc]
      rw [h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (hE q),
        Matrix.one_mul, sub_self]
    have h3 : (D q (q - 1))ᵀ = B q * (E q)ᵀ := by
      conv_lhs => rw [← hB2 q]
      simp only [E, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h3, Matrix.mul_assoc, h1, Matrix.mul_zero]

end Formula

variable {C} in
/-- **Other bases of the cochains.**  Milnor's torsion is the same in two families of bases of the
spaces of cochains which, in some order, have determinant `1` or `-1` in each other, such as two
orders or two families of orientations of the cells. -/
theorem IsMilnorTorsion.of_abs_det_eq_one {ι' : ℕ → Type*} [∀ q, Fintype (ι' q)]
    [∀ q, DecidableEq (ι' q)] {c : ∀ q, Module.Basis (ι q) ℝ (C.X q)}
    {c' : ∀ q, Module.Basis (ι' q) ℝ (C.X q)} {h : ∀ q, Module.Basis (κ q) ℝ (C.homology q)} {t : ℝ}
    (ht : IsMilnorTorsion C c h t) (e : ∀ q, ι q ≃ ι' q)
    (hc : ∀ q, |(c q).det (c' q ∘ e q)| = 1) : IsMilnorTorsion C c' h t := by
  obtain ⟨m, r, b, z, ε, hm, h1, h2, h3, rfl⟩ := ht
  refine ⟨m, r, b, z, fun q => (e q).symm.trans (ε q), hm, h1, h2, h3,
    Finset.prod_congr rfl fun q _ => ?_⟩
  set v := cochainFamily C b z q ∘ ε q
  have h4 : (c q).det v = (c q).det (c' q ∘ e q) * (c' q).det (v ∘ (e q).symm) := by
    have h5 := congrArg (fun f => f v)
      ((c q).det.eq_smul_basis_det ((c' q).reindex (e q).symm))
    rw [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_reindex,
      Module.Basis.coe_reindex, Equiv.symm_symm] at h5
    exact h5
  rw [h4, abs_mul, hc, one_mul]
  rfl

variable {C} in
/-- **Signs.**  Milnor's torsion is the same in two families of bases of the cohomology whose
vectors agree up to signs. -/
theorem IsMilnorTorsion.of_abs_eq_one {c : ∀ q, Module.Basis (ι q) ℝ (C.X q)}
    {h h' : ∀ q, Module.Basis (κ q) ℝ (C.homology q)} {t : ℝ} (ht : IsMilnorTorsion C c h t)
    (s : ∀ q, κ q → ℝ) (hs : ∀ q j, |s q j| = 1) (hh : ∀ q j, h' q j = s q j • h q j) :
    IsMilnorTorsion C c h' t := by
  obtain ⟨m, r, b, z, ε, hm, h1, h2, h3, rfl⟩ := ht
  refine ⟨m, r, b, fun q j => s q j • z q j, ε, hm, h1, h2,
    fun q j => by rw [map_smul, h3, hh], Finset.prod_congr rfl fun q _ => ?_⟩
  have h4 : cochainFamily C b (fun q j => s q j • z q j) q ∘ ε q = fun i =>
      Sum.elim (Sum.elim (fun _ => 1) (s q)) (fun _ => 1) (ε q i) •
        (cochainFamily C b z q ∘ ε q) i := by
    funext i
    rcases h : ε q i with (j | j) | j <;> simp [cochainFamily, h]
  rw [h4, AlternatingMap.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod,
    Finset.prod_eq_one fun i _ => ?_, one_mul]
  rcases ε q i with (j | j) | j <;> simp [hs]

/-- **Milnor's torsion exists and is unique.**  A bounded cochain complex of real vector spaces with
finite bases of the cochains and of the cohomology has exactly one torsion. -/
theorem existsUnique_isMilnorTorsion [∀ q, Finite (κ q)] (c : ∀ q, Module.Basis (ι q) ℝ (C.X q))
    (h : ∀ q, Module.Basis (κ q) ℝ (C.homology q)) {m : ℕ}
    (hm : ∀ q, m ≤ q → Subsingleton (C.X q)) : ∃! t, IsMilnorTorsion C c h t := by
  classical
  have : ∀ q, Fintype (κ q) := fun q => Fintype.ofFinite _
  have hD : ∀ p q x, (c p).equivFun (C.d q p x) =
      LinearMap.toMatrix (c q) (c p) (C.d q p).hom *ᵥ (c q).equivFun x := fun p q x =>
    (LinearMap.toMatrix_mulVec_repr (c q) (c p) (C.d q p).hom x).symm
  obtain ⟨Z, ζ, h1, h2, h3⟩ := exists_harmonic_cycles hD h
  exact ⟨_, (isMilnorTorsion_iff hD h1 h2 h3 hm _).2 rfl,
    fun t ht => (isMilnorTorsion_iff hD h1 h2 h3 hm t).1 ht⟩

variable {C} in
/-- **Milnor's torsion from any adapted bases.**  Let the coboundaries of the vectors `b q` of
`C^{q-1}` be a basis of the image of the coboundary in `C^q`, and let the `z q` be cocycles in the
classes `h q`.  The torsion is the product of the `|[d b_q, z_q, b_{q+1} / c_q]| ^ ((-1) ^ (q + 1))`,
for these `b` and `z` and in every order `e q` of the vectors. -/
theorem isMilnorTorsion_iff_eq_prod_abs_det [∀ q, Finite (κ q)]
    {c : ∀ q, Module.Basis (ι q) ℝ (C.X q)} {h : ∀ q, Module.Basis (κ q) ℝ (C.homology q)}
    {m : ℕ} {r : ℕ → ℕ} {b : ∀ q, Fin (r q) → C.X (q - 1)} {z : ∀ q, κ q → C.cycles q}
    (e : ∀ q, ι q ≃ (Fin (r q) ⊕ κ q) ⊕ Fin (r (q + 1))) (hm : ∀ q, m ≤ q → Subsingleton (C.X q))
    (hb : ∀ q, LinearIndependent ℝ fun j => C.d (q - 1) q (b q j))
    (hb' : ∀ q, LinearMap.range (C.d (q - 1) q).hom ≤
      Submodule.span ℝ (Set.range fun j => C.d (q - 1) q (b q j)))
    (hz : ∀ q j, C.homologyπ q (z q j) = h q j) (t : ℝ) :
    IsMilnorTorsion C c h t ↔ t = ∏ q ∈ Finset.range m,
      |(c q).det (cochainFamily C b z q ∘ e q)| ^ ((-1 : ℤ) ^ (q + 1)) := by
  have ht : IsMilnorTorsion C c h (∏ q ∈ Finset.range m,
      |(c q).det (cochainFamily C b z q ∘ e q)| ^ ((-1 : ℤ) ^ (q + 1))) :=
    ⟨m, r, b, z, e, hm, hb, hb', hz, rfl⟩
  exact ⟨fun h' => (existsUnique_isMilnorTorsion C c h hm).unique h' ht, fun h' => h' ▸ ht⟩

end Torsion
