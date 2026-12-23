import Canon.NumberTheory.ModularForms.CongruenceSubgroups
import Canon.NumberTheory.ModularForms.Cusps
import Canon.NumberTheory.ModularForms.UpperHalfPlane
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ModularForms.NormTrace

open Matrix CategoryTheory CategoryTheory.Limits ConjAct Pointwise CongruenceSubgroup
open AlgebraicTopology ExtendedUpperHalfPlane ModularCurve
open scoped MatrixGroups UpperHalfPlane Simplicial

noncomputable section
namespace ModularCurve

/-- The open modular curve `Y₀(N) = Γ₀(N) \ ℍ`, the orbits of `Γ₀(N)` on the upper half-plane,
with the quotient topology. For `N = 1` it is `SL(2, ℤ) \ ℍ`; the source's `N` is positive.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, unnumbered (Prop. 3.2), p. 37.
Catalogue: nt-def-modular-curve-y0-n. -/
abbrev Y0 (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Gamma0 N) ℍ

/-- The matrix `(n 0; 0 1) ∈ GL(2, ℚ)` (`n ≠ 0`), acting on `ℙ¹(ℚ)` by `α ↦ nα`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, (3.1.1), p. 37.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
def degeneracyMatrixRat (n : ℕ) [NeZero n] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(n : ℚ), 0; 0, 1] (by
    rw [det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
    exact NeZero.ne n)

/-- The matrix `α = (n 0; 0 1)` as an element of `GL(2, ℝ)`; `α • τ = nτ` on `ℍ`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, (3.1.1), p. 37.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
def degeneracyMatrix (n : ℕ) [NeZero n] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (degeneracyMatrixRat n)

/-- The degeneracy map `π₂ : Y₀(nN) → Y₀(N)`, `Γ₀(nN) τ ↦ Γ₀(N) nτ` (in moduli terms
`(E, C) ↦ (E/C[n], C/C[n])`): for `γ = (a b; c d) ∈ Γ₀(nN)`, `n · γτ = γ' (nτ)` with
`γ' = (a nb; c/n d) ∈ Γ₀(N)`. The source takes `gcd(n, N) = 1`; it is defined for all `n ≥ 1`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, (3.1.1), p. 37.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
def Y0.degeneracy₂ (n N : ℕ) [NeZero n] : Y0 (n * N) → Y0 N :=
  Quotient.map' (degeneracyMatrix n • ·) fun _ w h => by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    push_cast at hk
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, n * γ 0 1; N * k, γ 1 1], by
      have h1 := γ.det_coe; rw [det_fin_two] at h1; rw [det_fin_two_of]
      linear_combination h1 + γ 0 1 * hk⟩
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨⟨γ', Gamma0_mem.mpr (by
      simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, γ'])⟩, ?_⟩)
    change SpecialLinearGroup.mapGL ℝ γ' • degeneracyMatrix n • w =
      degeneracyMatrix n • SpecialLinearGroup.mapGL ℝ γ • w
    rw [← mul_smul, ← mul_smul]
    congr 1
    ext i j
    rw [Units.val_mul, Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix γ',
      SpecialLinearGroup.mapGL_coe_matrix γ, SpecialLinearGroup.map_apply_coe,
      SpecialLinearGroup.map_apply_coe,
      show (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, n * γ 0 1; N * k, γ 1 1] from rfl]
    fin_cases i <;> fin_cases j <;>
      simp only [algebraMap_int_eq, Fin.isValue, RingHom.mapMatrix_apply, Int.coe_castRingHom,
        degeneracyMatrix, degeneracyMatrixRat, GeneralLinearGroup.val_map_apply,
        GeneralLinearGroup.val_mkOfDetNeZero, Rat.coe_castHom, Fin.zero_eta, Fin.mk_one,
        Matrix.mul_apply, map_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero,
        cons_val_one, Fin.sum_univ_two, Rat.cast_natCast, Rat.cast_zero, Rat.cast_one, Int.cast_mul,
        Int.cast_natCast, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, hk] <;>
        ring

/-- The inclusion `Y₀(N) → X₀(N)`, `Γ₀(N) τ ↦ Γ₀(N) τ`, of the open modular curve into
`X₀(N) = Γ₀(N) \ ℍ*`; its image is the complement of the cusps.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, (3.1.1), p. 37.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
def Y0.toX0 (N : ℕ) : Y0 N → X0 N :=
  Quotient.map' ofUpperHalfPlane fun _ _ h => by
    obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨γ, rfl⟩)

/-- The degeneracy map `π₁ : Y₀(nN) → Y₀(N)`, `Γ₀(nN) τ ↦ Γ₀(N) τ` (in moduli terms
`(E, C) ↦ (E, C[N])`), induced by `Γ₀(nN) ≤ Γ₀(N)`; it is the restriction of `X0.degeneracy₁`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, (3.1.1), p. 37.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
def Y0.degeneracy₁ (n N : ℕ) : Y0 (n * N) → Y0 N :=
  Quotient.map' id fun _ _ h => by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨γ, Gamma0_mem.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨n, by push_cast; ring⟩
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ))))⟩, rfl⟩)

/-- The degeneracy map `π₁ : X₀(nN) → X₀(N)`, `Γ₀(nN) x ↦ Γ₀(N) x` on `ℍ* = ℍ ∪ ℙ¹(ℚ)`, as a
continuous map; on `Y₀(nN) ⊆ X₀(nN)` it is `Γ₀(nN) τ ↦ Γ₀(N) τ`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, (3.1.1), p. 37.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
def X0.degeneracy₁ (n N : ℕ) : C(X0 (n * N), X0 N) where
  toFun := Quotient.map' id fun _ _ h => by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨γ, Gamma0_mem.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨n, by push_cast; ring⟩
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ))))⟩, rfl⟩)
  continuous_toFun := Continuous.quotient_map' continuous_id _

/-- The degeneracy map `π₂ : X₀(nN) → X₀(N)`, `Γ₀(nN) x ↦ Γ₀(N) αx` with `α = (n 0; 0 1)`: `τ ↦ nτ`
on `ℍ` and `α ↦ nα` on the cusps `ℙ¹(ℚ)`, well defined as `α γ α⁻¹ = (a nb; c/n d) ∈ Γ₀(N)` for
`γ ∈ Γ₀(nN)`. It extends `Y0.degeneracy₂`; it is given as a function, its continuity for the
Satake topology being a field of `HeckeHomologyData`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, (3.1.1), p. 37.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
def X0.degeneracy₂ (n N : ℕ) [NeZero n] : X0 (n * N) → X0 N :=
  Quotient.map' (Sum.map (degeneracyMatrix n • ·) (degeneracyMatrixRat n • ·) :
      ExtendedUpperHalfPlane → ExtendedUpperHalfPlane) fun _ x h => by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    push_cast at hk
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, n * γ 0 1; N * k, γ 1 1], by
      have h1 := γ.det_coe; rw [det_fin_two] at h1; rw [det_fin_two_of]
      linear_combination h1 + γ 0 1 * hk⟩
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨⟨γ', Gamma0_mem.mpr (by
      simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, γ'])⟩, ?_⟩)
    rcases x with w | c
    · change Sum.inl (SpecialLinearGroup.mapGL ℝ γ' • degeneracyMatrix n • w) =
        Sum.inl (degeneracyMatrix n • SpecialLinearGroup.mapGL ℝ γ • w)
      rw [← mul_smul, ← mul_smul]
      congr 2
      ext i j
      rw [Units.val_mul, Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix γ',
        SpecialLinearGroup.mapGL_coe_matrix γ, SpecialLinearGroup.map_apply_coe,
        SpecialLinearGroup.map_apply_coe,
        show (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, n * γ 0 1; N * k, γ 1 1] from rfl]
      fin_cases i <;> fin_cases j <;>
        simp only [algebraMap_int_eq, Fin.isValue, RingHom.mapMatrix_apply, Int.coe_castRingHom,
          degeneracyMatrix, degeneracyMatrixRat, GeneralLinearGroup.val_map_apply,
          GeneralLinearGroup.val_mkOfDetNeZero, Rat.coe_castHom, Fin.zero_eta, Fin.mk_one,
          Matrix.mul_apply, map_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero,
          cons_val_one, Fin.sum_univ_two, Rat.cast_natCast, Rat.cast_zero, Rat.cast_one,
          Int.cast_mul, Int.cast_natCast, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add,
          hk] <;>
          ring
    · change Sum.inr (SpecialLinearGroup.mapGL ℚ γ' • degeneracyMatrixRat n • c) =
        Sum.inr (degeneracyMatrixRat n • SpecialLinearGroup.mapGL ℚ γ • c)
      rw [← mul_smul, ← mul_smul]
      congr 2
      ext i j
      rw [Units.val_mul, Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix γ',
        SpecialLinearGroup.mapGL_coe_matrix γ, SpecialLinearGroup.map_apply_coe,
        SpecialLinearGroup.map_apply_coe,
        show (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, n * γ 0 1; N * k, γ 1 1] from rfl]
      fin_cases i <;> fin_cases j <;>
        simp only [algebraMap_int_eq, Fin.isValue, RingHom.mapMatrix_apply, Int.coe_castRingHom,
          degeneracyMatrixRat, GeneralLinearGroup.val_mkOfDetNeZero, Fin.zero_eta, Fin.mk_one,
          Matrix.mul_apply, map_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero,
          cons_val_one, Fin.sum_univ_two, Int.cast_mul, Int.cast_natCast, mul_zero, mul_one,
          zero_mul, one_mul, add_zero, zero_add, hk] <;> ring

/-- `H₁(X₀(N), ℤ)`: the first singular homology group, with coefficients in `ℤ`, of `X₀(N)` with
its quotient topology (cycles of singular 1-simplices modulo boundaries of 2-chains).
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, unnumbered, p. 38.
Catalogue: nt-def-first-singular-homology-group. -/
def H1 (N : ℕ) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (.of ℤ ℤ)).obj (.of (X0 N))

/-- The push-forward `f_* : H₁(X₀(M), ℤ) → H₁(X₀(N), ℤ)` of a continuous map `f`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, unnumbered, p. 38.
Catalogue: nt-def-first-singular-homology-group. -/
def H1.map {M N : ℕ} (f : C(X0 M, X0 N)) : H1 M ⟶ H1 N :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (.of ℤ ℤ)).map (TopCat.ofHom f)

/-- The class `[γ] ∈ H₁(X₀(N), ℤ)` of `γ ∈ Γ₀(N)`: the image in `X₀(N)` of the segment from `i` to
`γ i` in `ℍ` is a singular 1-simplex whose end points agree in `X₀(N)`, hence a 1-cycle. Every class
is of this form (`Γ₀(N) → H₁(X₀(N), ℤ)` is onto), and `⟨f, [γ]⟩` is `CuspForm.periodPairing f γ`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, (3.1.2), p. 38.
Catalogue: nt-def-period-pairing-3. -/
def H1.ofGamma0 (N : ℕ) (γ : Gamma0 N) : H1 N :=
  let K := (TopCat.toSSet.obj (TopCat.of (X0 N))).chainComplex (ModuleCat.of ℤ ℤ)
  let w : ℍ := (γ : SL(2, ℤ)) • UpperHalfPlane.I
  let seg : C(stdSimplex ℝ (Fin 2), X0 N) :=
    ⟨fun t => Quotient.mk _ (ofUpperHalfPlane ⟨(UpperHalfPlane.I : ℂ) +
      (t 1 : ℝ) * ((w : ℂ) - UpperHalfPlane.I), by
        have h0 := stdSimplex.zero_le t 1
        have h1 := stdSimplex.le_one t 1
        have hw := w.im_pos
        have : 0 < (1 - t 1) + t 1 * w.im := by
          rcases h1.lt_or_eq with h | h
          · nlinarith [mul_nonneg h0 hw.le]
          · rw [h]; linarith
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im, zero_mul, add_zero, UpperHalfPlane.coe_im, UpperHalfPlane.I_im]
        linarith⟩), by
      have hι : Continuous (ofUpperHalfPlane : ℍ → ExtendedUpperHalfPlane) := by
        refine continuous_generateFrom_iff.mpr ?_
        rintro s (⟨U, hU, rfl⟩ | ⟨α, t, -, rfl⟩)
        · change IsOpen (Sum.inl ⁻¹' (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)))
          rwa [Set.preimage_image_eq _ Sum.inl_injective]
        · change IsOpen (Sum.inl ⁻¹' (insert (Sum.inr α)
            (Sum.inl '' UpperHalfPlane.horoball α t) : Set (ℍ ⊕ OnePoint ℚ)))
          rw [show (Sum.inl ⁻¹' (insert (Sum.inr α) (Sum.inl '' UpperHalfPlane.horoball α t) :
            Set (ℍ ⊕ OnePoint ℚ))) = UpperHalfPlane.horoball α t by ext; simp]
          cases α with
          | infty => exact isOpen_lt continuous_const UpperHalfPlane.continuous_im
          | coe q => exact isOpen_lt (continuous_dist.comp₂ UpperHalfPlane.continuous_coe
              continuous_const) continuous_const
      refine continuous_quotient_mk'.comp (hι.comp
        (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ?_))
      exact continuous_const.add ((Complex.continuous_ofReal.comp
        ((continuous_apply 1).comp continuous_subtype_val)).mul continuous_const)⟩
  let σ : (TopCat.toSSet.obj (TopCat.of (X0 N))) _⦋1⦌ := (TopCat.toSSetObjEquiv _ _).symm seg
  (forget₂ (ModuleCat.{0} ℤ) Ab).map (K.homologyπ 1)
    (K.cyclesMk ((forget₂ (ModuleCat.{0} ℤ) Ab).map
      ((TopCat.toSSet.obj (TopCat.of (X0 N))).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ)
      (1 : ℤ)) 0 (by simp only [ChainComplex.next_nat_succ]) (by
        have hδ : (TopCat.toSSet.obj (TopCat.of (X0 N))).δ 0 σ =
            (TopCat.toSSet.obj (TopCat.of (X0 N))).δ 1 σ := by
          apply (TopCat.toSSetObjEquiv _ _).injective
          ext p
          change seg (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) p) =
            seg (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) p)
          have h0 : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) p 1 = 1 := by
            have e : (ConcreteCategory.hom (SimplexCategory.δ (0 : Fin 2))) (0 : Fin 1) = 1 := rfl
            rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
              ← stdSimplex.sum_eq_one p]
            exact Finset.sum_congr rfl fun a _ => if_pos (by
              obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
              exact e)
          have h1 : stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) p 1 = 0 := by
            have e : (ConcreteCategory.hom (SimplexCategory.δ (1 : Fin 2))) (0 : Fin 1) = 0 := rfl
            rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
            simp only [Nat.reduceAdd, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
              stdSimplex.eq_one_of_unique, Finset.sum_const, nsmul_eq_mul, mul_one,
              Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
              Finset.mem_singleton, forall_eq, e, zero_ne_one, not_false_eq_true]
          simp only [seg, ContinuousMap.coe_mk, h0, h1, Complex.ofReal_one, Complex.ofReal_zero,
            one_mul, zero_mul, add_zero, add_sub_cancel]
          exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, rfl⟩)
        change ((forget₂ (ModuleCat.{0} ℤ) Ab).map
          ((TopCat.toSSet.obj (TopCat.of (X0 N))).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
            ((TopCat.toSSet.obj (TopCat.of (X0 N))).chainComplex (ModuleCat.of ℤ ℤ)).d (0 + 1) 0))
          (1 : ℤ) = 0
        rw [SSet.ιChainComplex_d]
        simp only [ModuleCat.forget₂_obj, Nat.reduceAdd, Int.reduceNeg, Fin.sum_univ_two,
          Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, hδ, one_smul, Nat.mod_succ,
          pow_one, neg_smul, add_neg_cancel, ModuleCat.forget₂_map, ModuleCat.hom_zero,
          ConcreteCategory.hom_ofHom, AddMonoidHom.coe_coe, LinearMap.zero_apply]))

/-- The set of cusps `Γ₀(N) \ ℙ¹(ℚ) ⊆ X₀(N)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, unnumbered (p. 39, prose).
Catalogue: nt-def-relative-homology-group. -/
def cusps (N : ℕ) : Set (X0 N) :=
  Set.range fun α : OnePoint ℚ => (Quotient.mk _ (cusp α) : X0 N)

/-- The relative homology `H₁(X₀(N), A; ℤ) = H₁(C_•(X₀(N)) / C_•(A))` of `X₀(N)` relative to a
subspace `A`: chains are taken modulo chains in `A`, so paths with end points in `A` are cycles.
`H₁(X₀(N), ℤ; {cusps})` is `relativeH1 N (cusps N)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, unnumbered (p. 39, prose).
Catalogue: nt-def-relative-homology-group. -/
def relativeH1 (N : ℕ) (A : Set (X0 N)) : ModuleCat.{0} ℤ :=
  (cokernel (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (.of ℤ ℤ)).map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of A ⟶ TopCat.of (X0 N)))).homology 1

/-- The data of the Hecke action on `H₁(X₀(N), ℤ)`: the continuity of `π₂ = X0.degeneracy₂ n N`
(`x ↦ nx` on `ℍ*`) and the transfer `π₂^*` from `H₁(X₀(N), ℤ)` to `H₁(X₀(nN), ℤ)` of the
branched covering `π₂`, with `π₂_* ∘ π₂^* = deg π₂ = [Γ₀(N) : Γ₀(nN)]`, pinned on the classes
`[g]` of `H1.ofGamma0` by the group transfer to the subgroup `H = Γ₀(N) ∩ α Γ₀(nN) α⁻¹` of `π₂`.
The level `N` is positive, as in the source: for `N = 0`, `π₂` has degree `n` but
`[Γ₀(0) : Γ₀(0)] = 1`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, unnumbered, p. 38.
Catalogue: nt-con-hecke-action-on-homology-of-a-modular-curve. -/
structure HeckeHomologyData (N n : ℕ) [NeZero N] [NeZero n] where
  /-- `π₂ : X₀(nN) → X₀(N)` is continuous. -/
  continuous_degeneracy₂ : Continuous (X0.degeneracy₂ n N)
  /-- The transfer `π₂^*`. -/
  transfer : H1 N ⟶ H1 (n * N)
  /-- `π₂_* ∘ π₂^*` is multiplication by `deg π₂ = [Γ₀(N) : Γ₀(nN)]`. -/
  transfer_comp : transfer ≫ H1.map ⟨X0.degeneracy₂ n N, continuous_degeneracy₂⟩ =
    ((Gamma0 (n * N)).relIndex (Gamma0 N) : ℤ) • 𝟙 _
  /-- `π₂^*` is the group transfer on classes: with `H = Γ₀(N) ∩ α Γ₀(nN) α⁻¹`, the transversal
  `t` of `Γ₀(N) / H` with `t_H = 1`, and `k_q = α⁻¹ (t_q⁻¹ g t_{g⁻¹q}) α ∈ Γ₀(nN)`,
  `π₂^* [g] = Σ_q [k_q]` (this is `MonoidHom.transfer` once `H1.ofGamma0` is additive). -/
  transfer_ofGamma0 :
    let H : Subgroup (Gamma0 N) := (toConjAct (degeneracyMatrixRat n) •
      (Gamma0 (n * N)).map (SpecialLinearGroup.mapGL ℚ)).comap
        ((SpecialLinearGroup.mapGL ℚ).comp (Gamma0 N).subtype)
    let t : Gamma0 N ⧸ H → Gamma0 N := fun q =>
      @ite _ (q = ((1 : Gamma0 N) : Gamma0 N ⧸ H)) (Classical.propDecidable _) 1 q.out
    ∀ (g : Gamma0 N) (k : Gamma0 N ⧸ H → Gamma0 (n * N)),
      (∀ q, SpecialLinearGroup.mapGL ℚ (k q : SL(2, ℤ)) = (degeneracyMatrixRat n)⁻¹ *
        SpecialLinearGroup.mapGL ℚ (((t q)⁻¹ * g * t (g⁻¹ • q) : Gamma0 N) : SL(2, ℤ)) *
          degeneracyMatrixRat n) →
      transfer (H1.ofGamma0 N g) = ∑ᶠ q, H1.ofGamma0 (n * N) (k q)

/-- The Hecke operator `Tₙ = π₁_* ∘ π₂^*` on `H₁(X₀(N), ℤ)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, unnumbered, p. 38.
Catalogue: nt-con-hecke-action-on-homology-of-a-modular-curve. -/
def HeckeHomologyData.heckeOperator {N n : ℕ} [NeZero N] [NeZero n] (d : HeckeHomologyData N n) :
    H1 N ⟶ H1 N :=
  d.transfer ≫ H1.map (X0.degeneracy₁ n N)

end ModularCurve

namespace UpperHalfPlane

/-- `2πi ∫_z^w f(τ) dτ`, integrated along the segment from `z` to `w` in `ℍ`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, (3.1.2), p. 38.
Catalogue: nt-def-period-pairing-3. -/
def periodIntegral (f : ℍ → ℂ) (z w : ℍ) : ℂ :=
  2 * Real.pi * Complex.I *
    ∫ t in (0 : ℝ)..1, f (ofComplex ((z : ℂ) + t * ((w : ℂ) - z))) * ((w : ℂ) - z)

end UpperHalfPlane

namespace CuspForm

/-- The pull-back `π₂^*(f(z) dz) = n f(nz) dz` of a weight-2 cusp form along `τ ↦ nτ`: in
Mathlib's normalisation `f ∣[2] α`, `α = (n 0; 0 1)`, a cusp form for `α⁻¹ Γ₀(N) α ⊇ Γ₀(nN)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, unnumbered (after (3.1.1)), p. 37.
Catalogue: nt-def-hecke-operator-8. -/
def degeneracyPullback (n : ℕ) [NeZero n] {N : ℕ} (f : CuspForm (Gamma0 N) 2) :
    CuspForm (toConjAct (degeneracyMatrix n)⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) 2 :=
  CuspForm.translate f (degeneracyMatrix n)

/-- The Hecke operator `Tₙ = π₁_* ∘ π₂^*` on `S₂(Γ₀(N))` for `gcd(n, N) = 1`: the trace from
`Γ₀(nN)` to `Γ₀(N)` of `π₂^* f`, `Tₙ f = Σ_{γ ∈ Γ₀(nN) \ Γ₀(N)} (f ∣[2] α) ∣[2] γ` (a finite sum:
`α⁻¹ Γ₀(N) α` and `Γ₀(N)` are commensurable, both being arithmetic). It is the standard `Tₙ`
(`ModularForm.heckeOperator 2 n`) for squarefree `n` only: for `n = p²` it is `T_{p²} - 1`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.1, unnumbered (after (3.1.1)), p. 37.
Catalogue: nt-def-hecke-operator-8. -/
def heckeOperator (n : ℕ) [NeZero n] {N : ℕ} [NeZero N] (_hn : n.Coprime N)
    (f : CuspForm (Gamma0 N) 2) : CuspForm (Gamma0 N) 2 :=
  haveI : (toConjAct (degeneracyMatrix n)⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).IsFiniteRelIndex
      (Gamma0 N) := by
    have h := Subgroup.IsArithmetic.conj (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
      (degeneracyMatrixRat n)⁻¹
    rw [map_inv] at h
    exact ⟨(h.is_commensurable.trans (Subgroup.IsArithmetic.is_commensurable
      (𝒢 := (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))).symm).1⟩
  CuspForm.trace (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (degeneracyPullback n f)

/-- The period pairing `⟨f, γ⟩ = 2πi ∫_{i}^{γ i} f(z) dz` of `f ∈ S₂(Γ₀(N))` with the class in
`H₁(X₀(N), ℤ)` of the image of a path from `i` to `γ i` (every class is of this form).
See more: Stein, *Modular Forms: A Computational Approach*, §3.1.1, (3.1.2), p. 38.
Catalogue: nt-def-period-pairing-3. -/
def periodPairing {N : ℕ} (f : CuspForm (Gamma0 N) 2) (γ : Gamma0 N) : ℂ :=
  UpperHalfPlane.periodIntegral f UpperHalfPlane.I ((γ : SL(2, ℤ)) • UpperHalfPlane.I)

end CuspForm
