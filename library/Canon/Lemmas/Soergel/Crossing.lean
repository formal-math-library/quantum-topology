import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Canon.Soergel.Rouquier
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Demazure
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.Monoidal
import Canon.Lemmas.Soergel.Normalisation

/-!
# The triply graded homology of one crossing on two strands

For the bimodule `B = R ⊗ R` over the invariants of a simple transposition this file records the
maps `μ (f ⊗ g) = f g` and `ν (f ⊗ g) = f ∂g` (with `∂` the divided difference operator), the
decomposition `t = μ(t) ⊗ 1 - (x ⊗ 1 - 1 ⊗ x) (ν(t) ⊗ 1)`, and the description of the central
elements as the multiples of `x_lo ⊗ 1 - 1 ⊗ x_hi`.

On two strands this computes the Hochschild cohomology of `B` and the maps induced on it by the
multiplication `B → R` and by the map `R → B`, `1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi`, hence the triply graded
homology of the complexes of one crossing in the normalisation of Hogancamp and Mellit:

* `Soergel.Crossing.finrank_HHH_rouquierHM_crossing`: for the braid `σ_1` it is that of the
  unknot, `(1 + a) / (1 - q)` in the variables `q = Q²`, `a = A Q⁻²`, without any shift;
* `Soergel.Crossing.finrank_HHH_rouquierHM_inverse_crossing`: for the braid `σ_1⁻¹` it is that
  of the unknot shifted by `Q⁻⁴ A T`.

These are the two Markov moves of the second kind in their smallest instance.

The last two sections pass to the normalisation of Elias and Hogancamp:

* `Soergel.Crossing.HHH_nonempty_linearEquiv_of_equiv`: an isomorphism of bimodules of bidegree
  `(a, b)` that commutes with the differentials up to a unit shifts the triply graded homology
  by `(a, b)`; in particular `Soergel.Crossing.finrank_HHH_shift` for the shift `Q^a T^b`;
* `Soergel.Crossing.finrank_HHH_rouquierEH_eq`: for a braid word of exponent sum `e`, the
  homology in the normalisation of Elias and Hogancamp is the one in the normalisation of
  Hogancamp and Mellit shifted by `(Q⁻¹ T)^e`;
* `Soergel.Crossing.finrank_HHH_rouquierEH_crossing` and
  `Soergel.Crossing.finrank_HHH_rouquierEH_inverse_crossing`: the two crossings on two strands.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace Crossing

open MvPolynomial

section Poly

variable (k : Type) [CommRing k] (n : ℕ)

/-- If the product of `X i - X j` and a polynomial is homogeneous of degree `b`, then the
polynomial is homogeneous of degree `b - 2`. -/
theorem mem_polyPiece_of_X_sub_X_mul_mem {i j : Fin n} (hij : i ≠ j) {b : ℤ}
    {h : MvPolynomial (Fin n) k} (hh : (X i - X j) * h ∈ polyPiece k n b) :
    h ∈ polyPiece k n (b - 2) := by
  classical
  have hX : (X i - X j : MvPolynomial (Fin n) k) ∈ polyPiece k n 2 :=
    sub_mem (X_mem_polyPiece k n i) (X_mem_polyPiece k n j)
  have hcomm : ∀ c : ℤ, Internal.proj (polyPiece k n) (isInternal_polyPiece k n) (c + 2) ∘ₗ
      LinearMap.mulLeft k (X i - X j : MvPolynomial (Fin n) k) =
      LinearMap.mulLeft k (X i - X j : MvPolynomial (Fin n) k) ∘ₗ
        Internal.proj (polyPiece k n) (isInternal_polyPiece k n) c := by
    intro c
    refine Internal.ext_of_isInternal (polyPiece k n) (isInternal_polyPiece k n) ?_
    intro e w hw
    have hw' : (X i - X j) * w ∈ polyPiece k n (e + 2) := by
      have := mul_mem_polyPiece k n 2 e _ _ hX hw
      rwa [add_comm] at this
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
    by_cases hec : c = e
    · subst hec
      rw [Internal.proj_of_mem _ _ hw', Internal.proj_of_mem _ _ hw]
    · rw [Internal.proj_of_mem_ne _ _ (fun h' : c + 2 = e + 2 => hec (by omega)) hw',
        Internal.proj_of_mem_ne _ _ hec hw, mul_zero]
  have key : ∀ c : ℤ, c ≠ b - 2 →
      Internal.proj (polyPiece k n) (isInternal_polyPiece k n) c h = 0 := by
    intro c hc
    have h1 := LinearMap.congr_fun (hcomm c) h
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply] at h1
    rw [Internal.proj_of_mem_ne _ _ (fun h' : c + 2 = b => hc (by omega)) hh] at h1
    exact (isRegular_X_sub_X hij).left (by
      change (X i - X j) * _ = (X i - X j) * 0
      rw [← h1, mul_zero])
  obtain ⟨s, hs⟩ := Internal.exists_finset_sum_proj (polyPiece k n) (isInternal_polyPiece k n) h
  rw [hs]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases hc : c = b - 2
  · subst hc
    exact Internal.proj_mem _ _ _ _
  · rw [key c hc]
    exact zero_mem _

/-- The divided difference operator lowers the degree by two. -/
theorem demazure_mem_polyPiece {i j : Fin n} (hij : i ≠ j) {b : ℤ}
    {g : MvPolynomial (Fin n) k} (hg : g ∈ polyPiece k n b) :
    demazure i j g ∈ polyPiece k n (b - 2) := by
  refine mem_polyPiece_of_X_sub_X_mul_mem k n hij ?_
  rw [demazure_spec]
  exact sub_mem hg (rename_mem_polyPiece k n _ b g hg)

end Poly

section Bimodule

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The two variables exchanged by the transposition are distinct. -/
theorem lo_ne_hi : lo n i ≠ hi n i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [lo, hi] at h'
  omega

/-- Invariant polynomials move across the tensor product. -/
theorem invariant_mul_tmul {s : MvPolynomial (Fin n) k} (hs : s ∈ invariants k n i)
    (f g : MvPolynomial (Fin n) k) :
    (s * f) ⊗ₜ[invariants k n i] g = f ⊗ₜ[invariants k n i] (s * g) :=
  TensorProduct.smul_tmul (R := invariants k n i) (⟨s, hs⟩ : invariants k n i) f g

/-- The map `ν : R ⊗ R → R` over the invariants sending `f ⊗ g` to `f ∂g`, where `∂` is the
divided difference operator of the two variables exchanged by the transposition. -/
def nu : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k :=
  (TensorProduct.lift (LinearMap.mk₂ (invariants k n i)
    (fun f g : MvPolynomial (Fin n) k => f * demazure (lo n i) (hi n i) g)
    (fun f f' g => add_mul _ _ _)
    (fun r f g => by
      change r.1 * f * _ = r.1 * (f * _)
      rw [mul_assoc])
    (fun f g g' => by rw [map_add, mul_add])
    (fun r f g => by
      change f * demazure (lo n i) (hi n i) (r.1 * g) = r.1 * (f * _)
      rw [demazure_invariant_mul (lo_ne_hi n i) ((mem_invariants k n i r.1).mp r.2),
        mul_left_comm]))).restrictScalars k

/-- The map `ν` on a pure tensor. -/
theorem nu_tmul (f g : MvPolynomial (Fin n) k) :
    nu k n i (f ⊗ₜ[invariants k n i] g) = f * demazure (lo n i) (hi n i) g := by
  simp [nu]

/-- The map `R → R ⊗ R` over the invariants sending `f` to `f ⊗ 1`. -/
def incl : MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k where
  toFun f := f ⊗ₜ[invariants k n i] 1
  map_add' f g := add_tmul _ _ _
  map_smul' c f := by rw [← smul_tmul']; rfl

/-- The map `f ↦ f ⊗ 1` evaluated. -/
theorem incl_apply (f : MvPolynomial (Fin n) k) :
    incl k n i f = f ⊗ₜ[invariants k n i] 1 := rfl

/-- The element `x_j ⊗ 1 - 1 ⊗ x_j` of `R ⊗ R` over the invariants. -/
def xi (j : Fin n) : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  X j ⊗ₜ[invariants k n i] 1 - 1 ⊗ₜ[invariants k n i] X j

/-- On the bimodule `B`, the operator `m ↦ x_j m - m x_j` is the multiplication by
`x_j ⊗ 1 - 1 ⊗ x_j`. -/
theorem soergel_theta (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (soergel k n i).theta j t = xi k n i j * t := by
  rw [xi, sub_mul]
  rfl

/-- The multiplication map sends `f ⊗ 1` to `f`. -/
theorem mulMap_incl (f : MvPolynomial (Fin n) k) : mulMap k n i (incl k n i f) = f := by
  rw [incl_apply, mulMap_tmul, mul_one]

/-- The multiplication map kills the multiples of `x_j ⊗ 1 - 1 ⊗ x_j`. -/
theorem mulMap_xi_mul (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    mulMap k n i (xi k n i j * t) = 0 := by
  rw [mulMap_mul, xi, map_sub, mulMap_tmul, mulMap_tmul, mul_one, one_mul, sub_self, zero_mul]

/-- Every element of `R ⊗ R` over the invariants is recovered from its images under `μ` and
`ν`: `t = μ(t) ⊗ 1 - (x ⊗ 1 - 1 ⊗ x) (ν(t) ⊗ 1)`, with `x` the variable of the lower strand. -/
theorem eq_incl_mulMap_sub
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    t = incl k n i (mulMap k n i t) - xi k n i (lo n i) * incl k n i (nu k n i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    have h0 : g - demazure (lo n i) (hi n i) g * X (lo n i) ∈ invariants k n i :=
      (mem_invariants k n i _).mpr (rename_swap_sub_demazure_mul_X (lo_ne_hi n i) g)
    have h1 : demazure (lo n i) (hi n i) g ∈ invariants k n i :=
      (mem_invariants k n i _).mpr (rename_swap_demazure (lo_ne_hi n i) g)
    have e0 := invariant_mul_tmul k n i h0 f 1
    have e1 := invariant_mul_tmul k n i h1 f (X (lo n i))
    rw [mulMap_tmul, nu_tmul, incl_apply, incl_apply, xi, sub_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      one_mul]
    calc f ⊗ₜ[invariants k n i] g
        = f ⊗ₜ[invariants k n i] ((g - demazure (lo n i) (hi n i) g * X (lo n i)) * 1) +
          f ⊗ₜ[invariants k n i] (demazure (lo n i) (hi n i) g * X (lo n i)) := by
          rw [← tmul_add, mul_one, sub_add_cancel]
      _ = ((g - demazure (lo n i) (hi n i) g * X (lo n i)) * f) ⊗ₜ[invariants k n i] 1 +
          (demazure (lo n i) (hi n i) g * f) ⊗ₜ[invariants k n i] X (lo n i) := by
          rw [e0, e1]
      _ = _ := by
          rw [show (g - demazure (lo n i) (hi n i) g * X (lo n i)) * f =
            f * g - X (lo n i) * (f * demazure (lo n i) (hi n i) g) by ring, sub_tmul,
            mul_comm (demazure (lo n i) (hi n i) g) f]
          abel
  | add x y hx hy =>
    simp only [map_add, mul_add]
    conv_lhs => rw [hx, hy]
    abel

/-- The map `ν` on a multiple of `x ⊗ 1 - 1 ⊗ x`, with `x` the variable of the lower strand. -/
theorem nu_xi_mul (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    nu k n i (xi k n i (lo n i) * t) =
      (X (lo n i) - X (hi n i)) * nu k n i t - mulMap k n i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [xi, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul, map_sub, nu_tmul, nu_tmul, nu_tmul, mulMap_tmul,
      demazure_mul (lo_ne_hi n i), demazure_X_left (lo_ne_hi n i), rename_X,
      Equiv.swap_apply_left]
    ring
  | add x y hx hy =>
    simp only [map_add, mul_add, hx, hy]
    ring

/-- The two variables exchanged by the transposition act on `R ⊗ R` with opposite differences
of the left and the right action. -/
theorem xi_lo_add_xi_hi : xi k n i (lo n i) + xi k n i (hi n i) = 0 := by
  have h := tmul_one_eq_one_tmul k n i _ (X_add_X_mem_invariants k n i)
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add (R := invariants k n i)] at h
  rw [xi, xi]
  linear_combination (exp := 1) h

/-- An element killed by `x ⊗ 1 - 1 ⊗ x` is mapped by the multiplication to a multiple of the
difference of the two variables. -/
theorem mulMap_eq_of_xi_mul_eq_zero
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : xi k n i (lo n i) * t = 0) :
    mulMap k n i t = (X (lo n i) - X (hi n i)) * nu k n i t := by
  have h := nu_xi_mul k n i t
  rw [ht, map_zero] at h
  linear_combination h

/-- An element killed by `x ⊗ 1 - 1 ⊗ x` and by the multiplication map is zero. -/
theorem eq_zero_of_xi_mul_eq_zero
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : xi k n i (lo n i) * t = 0) (hμ : mulMap k n i t = 0) : t = 0 := by
  have h := mulMap_eq_of_xi_mul_eq_zero k n i ht
  rw [hμ] at h
  have hν : nu k n i t = 0 :=
    (isRegular_X_sub_X (lo_ne_hi n i)).left (by
      change (X (lo n i) - X (hi n i)) * _ = (X (lo n i) - X (hi n i)) * 0
      rw [← h, mul_zero])
  rw [eq_incl_mulMap_sub k n i t, hμ, hν, map_zero, mul_zero, sub_zero]

/-- The element `x_lo ⊗ 1 - 1 ⊗ x_hi` is killed by every `x_j ⊗ 1 - 1 ⊗ x_j`. -/
theorem xi_mul_unitElement (j : Fin n) : xi k n i j * unitElement k n i = 0 := by
  rw [xi, sub_mul, X_tmul_one_mul_unitElement, sub_self]

/-- The multiplication map sends `x_lo ⊗ 1 - 1 ⊗ x_hi` to `x_lo - x_hi`. -/
theorem mulMap_unitElement :
    mulMap k n i (unitElement k n i) = X (lo n i) - X (hi n i) := by
  rw [unitElement, map_sub, mulMap_tmul, mulMap_tmul, mul_one, one_mul]

/-- The part of internal degree `a` of the bimodule `B` is spanned by the tensors of total
polynomial degree `a + 1`: the element `1 ⊗ 1` has internal degree `-1`. -/
theorem soergel_piece_zero (a : ℤ) :
    (soergel k n i).piece a 0 = soergelPiece k n i (a + 1) := by
  change (if (0 : ℤ) = 0 then soergelPiece k n i (a + 1) else ⊥) = _
  exact if_pos rfl

/-- The map `f ↦ f ⊗ 1` preserves the degree. -/
theorem incl_mem {a : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n a) :
    incl k n i f ∈ soergelPiece k n i a :=
  Submodule.subset_span ⟨a, f, 1, hf, by rw [sub_self]; exact one_mem_polyPiece k n, rfl⟩

/-- The map `ν` lowers the degree by two. -/
theorem nu_mem {a : ℤ} {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ soergelPiece k n i a) : nu k n i t ∈ polyPiece k n (a - 2) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    rw [nu_tmul]
    have := mul_mem_polyPiece k n p (a - p - 2) f _ hf
      (demazure_mem_polyPiece k n (lo_ne_hi n i) hg)
    rwa [show p + (a - p - 2) = a - 2 by ring] at this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The multiplication map preserves the degree. -/
theorem mulMap_mem_polyPiece {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ soergelPiece k n i a) : mulMap k n i t ∈ polyPiece k n a := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    rw [mulMap_tmul]
    have := mul_mem_polyPiece k n p (a - p) f g hf hg
    rwa [show p + (a - p) = a by ring] at this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end Bimodule

section Criteria

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The triply graded homology vanishes in the tridegrees without nonzero Koszul cochains. -/
theorem HHH_subsingleton_of_cochain {a j b : ℤ} (h : M.hochschildCochain a j b = ⊥) :
    Subsingleton (HHH M a j b) := by
  have hs : Subsingleton (M.hochschildCohomology a j b) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
    obtain ⟨ψ, rfl⟩ := M.hochschildClass_surjective a j b y
    have hφ : φ.1 ∈ M.hochschildCochain a j b := (Submodule.mem_inf.mp φ.2).1
    have hψ : ψ.1 ∈ M.hochschildCochain a j b := (Submodule.mem_inf.mp ψ.2).1
    rw [h, Submodule.mem_bot] at hφ hψ
    have : φ = ψ := Subtype.ext (hφ.trans hψ.symm)
    rw [this]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := HHH.mk_surjective M a j b x
  obtain ⟨y', rfl⟩ := HHH.mk_surjective M a j b y
  rw [Subsingleton.elim x' y']

/-- The triply graded homology vanishes in the tridegrees where the complex has no nonzero
element of the relevant bidegree. -/
theorem HHH_subsingleton_of_piece {a j b : ℤ} (h : M.piece (a + 2 * j) b = ⊥) :
    Subsingleton (HHH M a j b) := by
  refine HHH_subsingleton_of_cochain M ?_
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  funext I
  have := (hφ I).1
  rwa [h, Submodule.mem_bot] at this

/-- A class of the triply graded homology vanishes when its cocycle differs by a Koszul
coboundary from the image under the differential of a cocycle of the previous homological
degree. -/
theorem HHH_mk_eq_zero {a j b : ℤ} (φ : M.hochschildCocycle a j b)
    (hφ : M.hochschildClass a j b φ ∈ LinearMap.ker (M.hochschildMap a j b (b + 1) rfl))
    (ψ : Finset (Fin n) → M.carrier) (hψ : ψ ∈ M.hochschildCocycle a j (b - 1))
    (h : φ.1 - LinearMap.compLeft M.d (Finset (Fin n)) ψ ∈ M.hochschildCoboundary a j b) :
    HHH.mk M a j b ⟨M.hochschildClass a j b φ, hφ⟩ = 0 := by
  rw [HHH.mk_eq_zero_iff]
  refine ⟨M.hochschildClass a j (b - 1) ⟨ψ, hψ⟩, ?_⟩
  rw [hochschildMap_hochschildClass, eq_comm, hochschildClass_eq_iff]
  exact h

/-- If a class of the triply graded homology vanishes, then its cocycle differs by a Koszul
coboundary from the image under the differential of a cocycle of the previous homological
degree. -/
theorem exists_of_HHH_mk_eq_zero {a j b : ℤ} (φ : M.hochschildCocycle a j b)
    (hφ : M.hochschildClass a j b φ ∈ LinearMap.ker (M.hochschildMap a j b (b + 1) rfl))
    (h : HHH.mk M a j b ⟨M.hochschildClass a j b φ, hφ⟩ = 0) :
    ∃ ψ ∈ M.hochschildCocycle a j (b - 1),
      φ.1 - LinearMap.compLeft M.d (Finset (Fin n)) ψ ∈ M.hochschildCoboundary a j b := by
  rw [HHH.mk_eq_zero_iff] at h
  obtain ⟨y, hy⟩ := h
  obtain ⟨ψ, rfl⟩ := M.hochschildClass_surjective a j (b - 1) y
  refine ⟨ψ.1, ψ.2, ?_⟩
  rw [hochschildMap_hochschildClass] at hy
  have := (hochschildClass_eq_iff M _ _).mp hy.symm
  exact this

/-- The cocycle of a class of Hochschild cohomology killed by the map induced by the differential
is mapped by the differential to a Koszul coboundary. -/
theorem compLeft_mem_of_mem_ker {a j b : ℤ} (φ : M.hochschildCocycle a j b)
    (hφ : M.hochschildClass a j b φ ∈ LinearMap.ker (M.hochschildMap a j b (b + 1) rfl)) :
    LinearMap.compLeft M.d (Finset (Fin n)) φ.1 ∈ M.hochschildCoboundary a j (b + 1) := by
  rw [LinearMap.mem_ker, hochschildMap_hochschildClass, hochschildClass_eq_zero_iff] at hφ
  exact hφ

/-- A criterion for the vanishing of the triply graded homology in one tridegree. -/
theorem HHH_subsingleton_of_forall {a j b : ℤ}
    (h : ∀ φ ∈ M.hochschildCocycle a j b,
      LinearMap.compLeft M.d (Finset (Fin n)) φ ∈ M.hochschildCoboundary a j (b + 1) →
      ∃ ψ ∈ M.hochschildCocycle a j (b - 1),
        φ - LinearMap.compLeft M.d (Finset (Fin n)) ψ ∈ M.hochschildCoboundary a j b) :
    Subsingleton (HHH M a j b) := by
  have key : ∀ x : HHH M a j b, x = 0 := by
    intro x
    obtain ⟨⟨x', hx'⟩, rfl⟩ := HHH.mk_surjective M a j b x
    obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x'
    obtain ⟨ψ, hψ, hψ'⟩ := h φ.1 φ.2 (compLeft_mem_of_mem_ker M φ hx')
    exact HHH_mk_eq_zero M φ hx' ψ hψ hψ'
  exact ⟨fun x y => by rw [key x, key y]⟩

/-- A criterion for the triply graded homology to be free of rank one in one tridegree: a linear
functional on the Koszul cochains that kills the coboundaries and the images of the cocycles of
the previous homological degree, whose kernel on the cocycles consists of such elements, and
which takes the value one on a cocycle that the differential maps to a coboundary. -/
theorem HHH_nonempty_linearEquiv {a j b : ℤ}
    (Λ : (Finset (Fin n) → M.carrier) →ₗ[k] k)
    (h1 : ∀ φ ∈ M.hochschildCoboundary a j b, Λ φ = 0)
    (h2 : ∀ ψ ∈ M.hochschildCocycle a j (b - 1),
      Λ (LinearMap.compLeft M.d (Finset (Fin n)) ψ) = 0)
    (h3 : ∀ φ ∈ M.hochschildCocycle a j b, Λ φ = 0 →
      ∃ ψ ∈ M.hochschildCocycle a j (b - 1),
        φ - LinearMap.compLeft M.d (Finset (Fin n)) ψ ∈ M.hochschildCoboundary a j b)
    (φ₀ : Finset (Fin n) → M.carrier) (hφ₀ : φ₀ ∈ M.hochschildCocycle a j b)
    (hd : LinearMap.compLeft M.d (Finset (Fin n)) φ₀ ∈ M.hochschildCoboundary a j (b + 1))
    (hΛ : Λ φ₀ = 1) :
    Nonempty (HHH M a j b ≃ₗ[k] k) := by
  have hker : M.hochschildClass a j b ⟨φ₀, hφ₀⟩ ∈
      LinearMap.ker (M.hochschildMap a j b (b + 1) rfl) := by
    rw [LinearMap.mem_ker, hochschildMap_hochschildClass, hochschildClass_eq_zero_iff]
    exact hd
  let z₀ : HHH M a j b := HHH.mk M a j b ⟨M.hochschildClass a j b ⟨φ₀, hφ₀⟩, hker⟩
  have hsurj : ∀ z : HHH M a j b, ∃ c : k, c • z₀ = z := by
    intro z
    obtain ⟨⟨x', hx'⟩, rfl⟩ := HHH.mk_surjective M a j b z
    obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x'
    refine ⟨Λ φ.1, ?_⟩
    rw [← sub_eq_zero]
    have hmem : φ.1 - Λ φ.1 • φ₀ ∈ M.hochschildCocycle a j b :=
      sub_mem φ.2 (Submodule.smul_mem _ _ hφ₀)
    have hΛ0 : Λ (φ.1 - Λ φ.1 • φ₀) = 0 := by
      rw [map_sub, map_smul, hΛ, smul_eq_mul, mul_one, sub_self]
    obtain ⟨ψ, hψ, hψ'⟩ := h3 _ hmem hΛ0
    have hk : M.hochschildClass a j b ⟨φ.1 - Λ φ.1 • φ₀, hmem⟩ ∈
        LinearMap.ker (M.hochschildMap a j b (b + 1) rfl) := by
      have : M.hochschildClass a j b ⟨φ.1 - Λ φ.1 • φ₀, hmem⟩ =
          M.hochschildClass a j b φ - Λ φ.1 • M.hochschildClass a j b ⟨φ₀, hφ₀⟩ := by
        rw [← map_smul, ← map_sub]
        rfl
      rw [this]
      exact sub_mem hx' (Submodule.smul_mem _ _ hker)
    have hz := HHH_mk_eq_zero M ⟨φ.1 - Λ φ.1 • φ₀, hmem⟩ hk ψ hψ hψ'
    have : Λ φ.1 • z₀ - HHH.mk M a j b ⟨M.hochschildClass a j b φ, hx'⟩ =
        -HHH.mk M a j b ⟨M.hochschildClass a j b ⟨φ.1 - Λ φ.1 • φ₀, hmem⟩, hk⟩ := by
      rw [← map_smul, ← map_sub, ← map_neg]
      congr 1
      apply Subtype.ext
      change Λ φ.1 • M.hochschildClass a j b ⟨φ₀, hφ₀⟩ - M.hochschildClass a j b φ =
        -M.hochschildClass a j b ⟨φ.1 - Λ φ.1 • φ₀, hmem⟩
      rw [← map_smul, ← map_sub, ← map_neg]
      congr 1
      apply Subtype.ext
      change Λ φ.1 • φ₀ - φ.1 = -(φ.1 - Λ φ.1 • φ₀)
      abel
    rw [this, hz, neg_zero]
  have hinj : ∀ c : k, c • z₀ = 0 → c = 0 := by
    intro c hc
    have hmem : c • φ₀ ∈ M.hochschildCocycle a j b := Submodule.smul_mem _ _ hφ₀
    have hk : M.hochschildClass a j b ⟨c • φ₀, hmem⟩ ∈
        LinearMap.ker (M.hochschildMap a j b (b + 1) rfl) := by
      have : M.hochschildClass a j b ⟨c • φ₀, hmem⟩ =
          c • M.hochschildClass a j b ⟨φ₀, hφ₀⟩ := by
        rw [← map_smul]
        rfl
      rw [this]
      exact Submodule.smul_mem _ _ hker
    have hz : HHH.mk M a j b ⟨M.hochschildClass a j b ⟨c • φ₀, hmem⟩, hk⟩ = 0 := by
      rw [← hc, ← map_smul]
      congr 1
    obtain ⟨ψ, hψ, hψ'⟩ := exists_of_HHH_mk_eq_zero M ⟨c • φ₀, hmem⟩ hk hz
    have h' := h1 _ hψ'
    rw [map_sub, map_smul, hΛ, h2 ψ hψ, sub_zero, smul_eq_mul, mul_one] at h'
    exact h'
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (HHH M a j b) z₀) ⟨?_, ?_⟩).symm⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact hinj c hc
  · intro z
    obtain ⟨c, hc⟩ := hsurj z
    exact ⟨c, hc⟩

end Criteria

section Complex

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The component in `B_i(-1)` of an element of the complex of a positive crossing. -/
def fstHM : (positiveHM k n i).carrier →ₗ[k]
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  LinearMap.fst k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k)

/-- The component in `R` of an element of the complex of a positive crossing. -/
def sndHM : (positiveHM k n i).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  LinearMap.snd k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k)

/-- The inclusion of `B_i(-1)` into the complex of a positive crossing. -/
def inlHM : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
    (positiveHM k n i).carrier :=
  LinearMap.inl k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k)

/-- The inclusion of `R` into the complex of a positive crossing. -/
def inrHM : MvPolynomial (Fin n) k →ₗ[k] (positiveHM k n i).carrier :=
  LinearMap.inr k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k)

/-- The `B`-component of an element of the `B`-term. -/
theorem fstHM_inlHM (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    fstHM k n i (inlHM k n i t) = t := rfl

/-- The `R`-component of an element of the `B`-term vanishes. -/
theorem sndHM_inlHM (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    sndHM k n i (inlHM k n i t) = 0 := rfl

/-- The `B`-component of an element of the `R`-term vanishes. -/
theorem fstHM_inrHM (f : MvPolynomial (Fin n) k) : fstHM k n i (inrHM k n i f) = 0 := rfl

/-- The `R`-component of an element of the `R`-term. -/
theorem sndHM_inrHM (f : MvPolynomial (Fin n) k) : sndHM k n i (inrHM k n i f) = f := rfl

/-- An element of the complex of the positive crossing is determined by its two components. -/
theorem ext_HM {m m' : (positiveHM k n i).carrier} (h1 : fstHM k n i m = fstHM k n i m')
    (h2 : sndHM k n i m = sndHM k n i m') : m = m' :=
  Prod.ext h1 h2

/-- The differential of the complex of the positive crossing has no `B`-component. -/
theorem fstHM_d (m : (positiveHM k n i).carrier) : fstHM k n i ((positiveHM k n i).d m) = 0 := by
  change (((-1 : ℤ).negOnePow : ℤ) : k) •
    (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) = 0
  rw [smul_zero]

/-- The `R`-component of the differential of the complex of the positive crossing is the
multiplication map applied to the `B`-component. -/
theorem sndHM_d (m : (positiveHM k n i).carrier) :
    sndHM k n i ((positiveHM k n i).d m) = mulMap k n i (fstHM k n i m) := by
  change mulMap k n i (fstHM k n i m) + (0 : MvPolynomial (Fin n) k) = _
  rw [add_zero]

/-- The operator `m ↦ x_j m - m x_j` on the `B`-component of the complex of the positive
crossing. -/
theorem fstHM_theta (j : Fin n) (m : (positiveHM k n i).carrier) :
    fstHM k n i ((positiveHM k n i).theta j m) = xi k n i j * fstHM k n i m := by
  rw [xi, sub_mul]
  rfl

/-- The operator `m ↦ x_j m - m x_j` vanishes on the `R`-component of the complex of the
positive crossing. -/
theorem sndHM_theta (j : Fin n) (m : (positiveHM k n i).carrier) :
    sndHM k n i ((positiveHM k n i).theta j m) = 0 := by
  change X j * sndHM k n i m - X j * sndHM k n i m = 0
  rw [sub_self]

/-- The bigraded parts of the complex of the positive crossing in terms of the two components:
`B` sits in homological degree `-1` and `R` in homological degree `0`. -/
theorem mem_positiveHM_piece_iff (a b : ℤ) (m : (positiveHM k n i).carrier) :
    m ∈ (positiveHM k n i).piece a b ↔
      fstHM k n i m ∈ (if b = -1 then soergelPiece k n i a else ⊥) ∧
        sndHM k n i m ∈ (if b = 0 then polyPiece k n a else ⊥) := by
  change fstHM k n i m ∈ (if b - -1 = 0 then soergelPiece k n i (a - 1 + 1) else ⊥) ∧
    sndHM k n i m ∈ (if b = 0 then polyPiece k n a else ⊥) ↔ _
  rw [sub_add_cancel]
  simp only [sub_eq_zero]

/-- The Koszul differential of the complex of a positive crossing has no component in `R`. -/
theorem sndHM_koszulD (φ : Finset (Fin n) → (positiveHM k n i).carrier) (I : Finset (Fin n)) :
    sndHM k n i ((positiveHM k n i).koszulD φ I) = 0 := by
  rw [BimoduleComplex.koszulD_apply, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_zsmul, sndHM_theta, smul_zero]

end Complex

section Fam

variable {V : Type*}

/-- The family indexed by the subsets of `{0, 1}` with the four given values. -/
def fam (x₀ x₁ x₂ x₃ : V) : Finset (Fin 2) → V := fun I =>
  if I = ∅ then x₀ else if I = {0} then x₁ else if I = {1} then x₂ else x₃

/-- The four sets of variables on two strands. -/
theorem finset_fin_two (I : Finset (Fin 2)) : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
  revert I
  decide

@[simp] theorem fam_empty (x₀ x₁ x₂ x₃ : V) : fam x₀ x₁ x₂ x₃ ∅ = x₀ := if_pos rfl

@[simp] theorem fam_zero (x₀ x₁ x₂ x₃ : V) : fam x₀ x₁ x₂ x₃ {0} = x₁ := by
  rw [fam, if_neg (by decide), if_pos rfl]

@[simp] theorem fam_one (x₀ x₁ x₂ x₃ : V) : fam x₀ x₁ x₂ x₃ {1} = x₂ := by
  rw [fam, if_neg (by decide), if_neg (by decide), if_pos rfl]

@[simp] theorem fam_pair (x₀ x₁ x₂ x₃ : V) : fam x₀ x₁ x₂ x₃ {0, 1} = x₃ := by
  rw [fam, if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- Two families indexed by the sets of two variables are equal if their four members are. -/
theorem fam_ext {φ ψ : Finset (Fin 2) → V} (h₀ : φ ∅ = ψ ∅) (h₁ : φ {0} = ψ {0})
    (h₂ : φ {1} = ψ {1}) (h₃ : φ {0, 1} = ψ {0, 1}) : φ = ψ := by
  funext I
  rcases finset_fin_two I with rfl | rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

end Fam

section Koszul

open BimoduleComplex

variable {k : Type} [CommRing k] (M : BimoduleComplex k 2)

/-- The Koszul differential has no component on the empty set. -/
theorem koszulD_empty (φ : Finset (Fin 2) → M.carrier) : M.koszulD φ ∅ = 0 := by
  rw [koszulD_apply, Finset.sum_empty]

/-- The Koszul differential on the set of the first variable. -/
theorem koszulD_zero (φ : Finset (Fin 2) → M.carrier) : M.koszulD φ {0} = M.theta 0 (φ ∅) := by
  have h : koszulSign ({0} : Finset (Fin 2)) 0 = 1 := by decide
  have e : ({0} : Finset (Fin 2)).erase 0 = ∅ := by decide
  rw [koszulD_apply, Finset.sum_singleton, h, e, one_smul]

/-- The Koszul differential on the set of the second variable. -/
theorem koszulD_one (φ : Finset (Fin 2) → M.carrier) : M.koszulD φ {1} = M.theta 1 (φ ∅) := by
  have h : koszulSign ({1} : Finset (Fin 2)) 1 = 1 := by decide
  have e : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
  rw [koszulD_apply, Finset.sum_singleton, h, e, one_smul]

/-- The Koszul differential on the set of both variables. -/
theorem koszulD_pair (φ : Finset (Fin 2) → M.carrier) :
    M.koszulD φ {0, 1} = M.theta 0 (φ {1}) - M.theta 1 (φ {0}) := by
  have h0 : koszulSign ({0, 1} : Finset (Fin 2)) 0 = 1 := by decide
  have h1 : koszulSign ({0, 1} : Finset (Fin 2)) 1 = -1 := by decide
  have e0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [koszulD_apply, Finset.sum_pair (by decide), h0, h1, e0, e1, one_smul, neg_one_smul,
    sub_eq_add_neg]

/-- A family on the subsets of `{0, 1}` is a Koszul cochain of Hochschild degree `j` when its
values are homogeneous and vanish on the subsets whose size is not `j`. -/
theorem mem_hochschildCochain_two {a j b : ℤ} {φ : Finset (Fin 2) → M.carrier}
    (h : ∀ I, φ I ∈ M.piece (a + 2 * j) b) (z₀ : j ≠ 0 → φ ∅ = 0) (z₁ : j ≠ 1 → φ {0} = 0)
    (z₂ : j ≠ 1 → φ {1} = 0) (z₃ : j ≠ 2 → φ {0, 1} = 0) :
    φ ∈ M.hochschildCochain a j b := by
  intro I
  refine ⟨h I, ?_⟩
  rcases finset_fin_two I with rfl | rfl | rfl | rfl
  · intro hj
    exact z₀ fun h0 => hj (by rw [h0]; rfl)
  · intro hj
    exact z₁ fun h0 => hj (by rw [h0]; rfl)
  · intro hj
    exact z₂ fun h0 => hj (by rw [h0]; rfl)
  · intro hj
    exact z₃ fun h0 => hj (by rw [h0]; rfl)

end Koszul

section CrossingAlgebra

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The multiples of `x_lo ⊗ 1 - 1 ⊗ x_hi` are killed by every `x_j ⊗ 1 - 1 ⊗ x_j`. -/
theorem xi_mul_unitMap (j : Fin n) (c : MvPolynomial (Fin n) k) :
    xi k n i j * unitMap k n i c = 0 := by
  rw [unitMap_apply, mul_left_comm, xi_mul_unitElement, mul_zero]

/-- The multiplication map after the map `c ↦ c (x_lo ⊗ 1 - 1 ⊗ x_hi)` is the multiplication by
`x_lo - x_hi`. -/
theorem mulMap_unitMap (c : MvPolynomial (Fin n) k) :
    mulMap k n i (unitMap k n i c) = c * (X (lo n i) - X (hi n i)) := by
  rw [unitMap_apply, mulMap_mul, mulMap_tmul, mul_one, mulMap_unitElement]

/-- The map `c ↦ c (x_lo ⊗ 1 - 1 ⊗ x_hi)` raises the degree by two. -/
theorem unitMap_mem_soergelPiece {a : ℤ} {c : MvPolynomial (Fin n) k}
    (hc : c ∈ polyPiece k n a) : unitMap k n i c ∈ soergelPiece k n i (a + 2) := by
  have h := unitMap_mem k n i a 0 c (by rw [regular_piece_zero]; exact hc)
  rw [soergel_piece_zero] at h
  rwa [show a + 1 + 1 = a + 2 by ring] at h

/-- The `d`-th power of a variable has degree `2 d`. -/
theorem X_pow_mem_polyPiece (j : Fin n) (d : ℕ) :
    (X j ^ d : MvPolynomial (Fin n) k) ∈ polyPiece k n (2 * (d : ℤ)) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact one_mem_polyPiece k n
  | succ d ih =>
    rw [pow_succ]
    have := mul_mem_polyPiece k n _ _ _ _ ih (X_mem_polyPiece k n j)
    rwa [show 2 * (d : ℤ) + 2 = 2 * ((d + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The `B`-component of an element of homological degree `-1` of the complex of the positive
crossing has the same internal degree. -/
theorem fstHM_mem_of_mem_piece {a b : ℤ} {m : (positiveHM k n i).carrier}
    (hm : m ∈ (positiveHM k n i).piece a b) (hb : b = -1) :
    fstHM k n i m ∈ soergelPiece k n i a := by
  have h := ((mem_positiveHM_piece_iff k n i a b m).mp hm).1
  rwa [if_pos hb] at h

/-- Outside homological degree `0` the `R`-component of a homogeneous element of the complex
of the positive crossing vanishes. -/
theorem sndHM_eq_zero_of_mem_piece {a b : ℤ} {m : (positiveHM k n i).carrier}
    (hm : m ∈ (positiveHM k n i).piece a b) (hb : b ≠ 0) : sndHM k n i m = 0 := by
  have h := ((mem_positiveHM_piece_iff k n i a b m).mp hm).2
  rwa [if_neg hb, Submodule.mem_bot] at h

/-- Outside homological degree `-1` the `B`-component of a homogeneous element of the complex
of the positive crossing vanishes. -/
theorem fstHM_eq_zero_of_mem_piece {a b : ℤ} {m : (positiveHM k n i).carrier}
    (hm : m ∈ (positiveHM k n i).piece a b) (hb : b ≠ -1) : fstHM k n i m = 0 := by
  have h := ((mem_positiveHM_piece_iff k n i a b m).mp hm).1
  rwa [if_neg hb, Submodule.mem_bot] at h

/-- The `R`-component of an element of homological degree `0` of the complex of the positive
crossing has the same internal degree. -/
theorem sndHM_mem_of_mem_piece {a b : ℤ} {m : (positiveHM k n i).carrier}
    (hm : m ∈ (positiveHM k n i).piece a b) (hb : b = 0) :
    sndHM k n i m ∈ polyPiece k n a := by
  have h := ((mem_positiveHM_piece_iff k n i a b m).mp hm).2
  rwa [if_pos hb] at h

/-- A homogeneous element of `B`, placed in the `B`-term, is homogeneous of homological degree
`-1`. -/
theorem inlHM_mem_piece {a b : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ soergelPiece k n i a) (hb : b = -1) :
    inlHM k n i t ∈ (positiveHM k n i).piece a b := by
  rw [mem_positiveHM_piece_iff, fstHM_inlHM, sndHM_inlHM, if_pos hb]
  exact ⟨ht, zero_mem _⟩

/-- A homogeneous polynomial, placed in the `R`-term, is homogeneous of homological degree `0`. -/
theorem inrHM_mem_piece {a b : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n a)
    (hb : b = 0) : inrHM k n i f ∈ (positiveHM k n i).piece a b := by
  rw [mem_positiveHM_piece_iff, fstHM_inrHM, sndHM_inrHM, if_pos hb]
  exact ⟨zero_mem _, hf⟩

/-- The complex of the positive crossing vanishes outside the homological degrees `-1` and `0`. -/
theorem positiveHM_piece_eq_bot {a b : ℤ} (h1 : b ≠ -1) (h0 : b ≠ 0) :
    (positiveHM k n i).piece a b = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_bot]
  exact ext_HM k n i (by rw [fstHM_eq_zero_of_mem_piece k n i hm h1, map_zero])
    (by rw [sndHM_eq_zero_of_mem_piece k n i hm h0, map_zero])

/-- In homological degree `0` the complex of the positive crossing vanishes in the internal
degrees in which the polynomial ring does. -/
theorem positiveHM_piece_eq_bot_of_polyPiece {a : ℤ} (h : polyPiece k n a = ⊥) :
    (positiveHM k n i).piece a 0 = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_bot]
  have h2 := sndHM_mem_of_mem_piece k n i hm rfl
  rw [h, Submodule.mem_bot] at h2
  exact ext_HM k n i (by rw [fstHM_eq_zero_of_mem_piece k n i hm (by norm_num), map_zero])
    (by rw [h2, map_zero])

/-- The operators `m ↦ x_j m - m x_j` vanish on the `R`-term. -/
theorem theta_inrHM (j : Fin n) (f : MvPolynomial (Fin n) k) :
    (positiveHM k n i).theta j (inrHM k n i f) = 0 :=
  ext_HM k n i (by rw [fstHM_theta, fstHM_inrHM, mul_zero, map_zero])
    (by rw [sndHM_theta, map_zero])

/-- The differential of the complex of the positive crossing vanishes on the `R`-term. -/
theorem d_inrHM (f : MvPolynomial (Fin n) k) : (positiveHM k n i).d (inrHM k n i f) = 0 :=
  ext_HM k n i (by rw [fstHM_d, map_zero])
    (by rw [sndHM_d, fstHM_inrHM, map_zero, map_zero])

/-- The operator `m ↦ x_j m - m x_j` on the `B`-term. -/
theorem theta_inlHM (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (positiveHM k n i).theta j (inlHM k n i t) = inlHM k n i (xi k n i j * t) :=
  ext_HM k n i (by rw [fstHM_theta, fstHM_inlHM, fstHM_inlHM])
    (by rw [sndHM_theta, sndHM_inlHM])

/-- The differential of the complex of the positive crossing on the `B`-term is the
multiplication map. -/
theorem d_inlHM (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (positiveHM k n i).d (inlHM k n i t) = inrHM k n i (mulMap k n i t) :=
  ext_HM k n i (by rw [fstHM_d, fstHM_inrHM])
    (by rw [sndHM_d, fstHM_inlHM, sndHM_inrHM])

end CrossingAlgebra

section TwoPoly

variable (k : Type) [CommRing k]

/-- The sum of the coefficients of a polynomial in two variables: its value at `(1, 1)`. -/
def eps : MvPolynomial (Fin 2) k →ₗ[k] k :=
  (aeval (fun _ : Fin 2 => (1 : k))).toLinearMap

/-- The sum of the coefficients is multiplicative. -/
theorem eps_mul (f g : MvPolynomial (Fin 2) k) : eps k (f * g) = eps k f * eps k g :=
  map_mul (aeval (fun _ : Fin 2 => (1 : k))) f g

/-- The sum of the coefficients of a variable is one. -/
theorem eps_X (j : Fin 2) : eps k (X j) = 1 :=
  aeval_X (fun _ : Fin 2 => (1 : k)) j

/-- The sum of the coefficients of a multiple of `x_0 - x_1` vanishes. -/
theorem eps_X_sub_X_mul (c : MvPolynomial (Fin 2) k) : eps k ((X 0 - X 1) * c) = 0 := by
  rw [eps_mul, map_sub, eps_X, eps_X, sub_self, zero_mul]

/-- The sum of the coefficients of a power of a variable is one. -/
theorem eps_X_pow (d : ℕ) : eps k (X 1 ^ d) = 1 := by
  change aeval (fun _ : Fin 2 => (1 : k)) (X 1 ^ d) = 1
  rw [map_pow, aeval_X, one_pow]

/-- Every polynomial in two variables differs from its image under the substitution of the
second variable for the first by a multiple of the difference of the variables. -/
theorem exists_mul_eq_sub_collapse (r : MvPolynomial (Fin 2) k) :
    ∃ c, (X 0 - X 1) * c = r - aeval (fun _ : Fin 2 => (X 1 : MvPolynomial (Fin 2) k)) r := by
  induction r using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨cp, hcp⟩ := hp
    obtain ⟨cq, hcq⟩ := hq
    exact ⟨cp + cq, by rw [mul_add, hcp, hcq, map_add]; ring⟩
  | mul_X p j hp =>
    obtain ⟨c, hc⟩ := hp
    by_cases hj : j = 0
    · subst hj
      refine ⟨c * X 0 + aeval (fun _ : Fin 2 => (X 1 : MvPolynomial (Fin 2) k)) p, ?_⟩
      rw [map_mul, aeval_X]
      linear_combination X 0 * hc
    · have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
      subst hj1
      refine ⟨c * X 1, ?_⟩
      rw [map_mul, aeval_X]
      linear_combination X 1 * hc

/-- Substituting the second variable for both variables in a homogeneous polynomial of degree
`2 d` (each variable having degree two) gives the sum of its coefficients times the `d`-th power
of the second variable. -/
theorem collapse_of_mem_polyPiece {d : ℕ} {r : MvPolynomial (Fin 2) k}
    (hr : r ∈ polyPiece k 2 (2 * (d : ℤ))) :
    aeval (fun _ : Fin 2 => (X 1 : MvPolynomial (Fin 2) k)) r = C (eps k r) * X 1 ^ d := by
  have hmon : ∀ m ∈ r.support,
      aeval (fun _ : Fin 2 => (X 1 : MvPolynomial (Fin 2) k)) (monomial m (coeff m r)) =
        C (coeff m r) * X 1 ^ d := by
    intro m hm
    have hdeg : m.degree = d := by
      have := (mem_polyPiece_iff k 2).mp hr m (mem_support_iff.mp hm)
      omega
    rw [aeval_monomial, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hdeg, Finsupp.degree_apply]
    rfl
  have heps : eps k r = ∑ m ∈ r.support, coeff m r := by
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change aeval (fun _ : Fin 2 => (1 : k)) (monomial m (coeff m r)) = _
    rw [aeval_monomial]
    simp
  conv_lhs => rw [r.as_sum]
  rw [map_sum, Finset.sum_congr rfl hmon, ← Finset.sum_mul, heps, map_sum]

/-- A homogeneous polynomial in two variables whose coefficients add up to zero is a multiple of
the difference of the variables. -/
theorem exists_eq_X_sub_X_mul {d : ℕ} {r : MvPolynomial (Fin 2) k}
    (hr : r ∈ polyPiece k 2 (2 * (d : ℤ))) (h : eps k r = 0) :
    ∃ c ∈ polyPiece k 2 (2 * (d : ℤ) - 2), r = (X 0 - X 1) * c := by
  obtain ⟨c, hc⟩ := exists_mul_eq_sub_collapse k r
  rw [collapse_of_mem_polyPiece k hr, h, map_zero, zero_mul, sub_zero] at hc
  exact ⟨c, mem_polyPiece_of_X_sub_X_mul_mem k 2 (i := 0) (j := 1) (by decide)
    (by rw [hc]; exact hr), hc.symm⟩

end TwoPoly

section Two

open BimoduleComplex

variable (k : Type) [CommRing k]


/-- On two strands the first of the two exchanged variables is `x_0`. -/
theorem lo_two : lo 2 (0 : Fin (2 - 1)) = 0 := rfl

/-- On two strands the second of the two exchanged variables is `x_1`. -/
theorem hi_two : hi 2 (0 : Fin (2 - 1)) = 1 := rfl

/-- A set of variables on two strands has at most two elements. -/
theorem card_fin_two (I : Finset (Fin 2)) : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by
  revert I
  decide

/-- On two strands, `x_1 ⊗ 1 - 1 ⊗ x_1 = -(x_0 ⊗ 1 - 1 ⊗ x_0)` in `B`. -/
theorem xi_one_eq : (xi k 2 0 1) = -(xi k 2 0 0) := by
  have h := xi_lo_add_xi_hi k 2 0
  rw [lo_two, hi_two] at h
  exact eq_neg_of_add_eq_zero_right h

/-- On two strands every element of `B` is `μ(t) ⊗ 1 - (x_0 ⊗ 1 - 1 ⊗ x_0) (ν(t) ⊗ 1)`. -/
theorem eq_incl_sub_two
    (t : MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k) :
    t = (incl k 2 0) ((mulMap k 2 0) t) - (xi k 2 0 0) * (incl k 2 0) ((nu k 2 0) t) := by
  have h := eq_incl_mulMap_sub k 2 0 t
  rw [lo_two] at h
  exact h

/-- On two strands, an element `t` of `B` killed by `x_0 ⊗ 1 - 1 ⊗ x_0` has
`μ(t) = (x_0 - x_1) ν(t)`. -/
theorem mulMap_eq_two {t : MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k}
    (ht : (xi k 2 0 0) * t = 0) : (mulMap k 2 0) t = (X 0 - X 1) * (nu k 2 0) t := by
  have h := mulMap_eq_of_xi_mul_eq_zero k 2 0 (t := t) (by rw [lo_two]; exact ht)
  rw [lo_two, hi_two] at h
  exact h

/-- On two strands, an element of `B` killed by `x_0 ⊗ 1 - 1 ⊗ x_0` and by the multiplication
map vanishes. -/
theorem eq_zero_two {t : MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k}
    (ht : (xi k 2 0 0) * t = 0) (hμ : (mulMap k 2 0) t = 0) : t = 0 :=
  eq_zero_of_xi_mul_eq_zero k 2 0 (by rw [lo_two]; exact ht) hμ

/-- On two strands the multiplication map sends `c (x_0 ⊗ 1 - 1 ⊗ x_1)` to `c (x_0 - x_1)`. -/
theorem mulMap_unitMap_two (c : MvPolynomial (Fin 2) k) :
    (mulMap k 2 0) ((unitMap k 2 0) c) = c * (X 0 - X 1) := by
  have h := mulMap_unitMap k 2 0 c
  rw [lo_two, hi_two] at h
  exact h

/-- An element of `R ⊗ R` killed by the multiplication map is a multiple of `x ⊗ 1 - 1 ⊗ x`. -/
theorem eq_xi_mul_of_mulMap_eq_zero
    {t : MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k}
        (hμ : (mulMap k 2 0) t = 0) :
    t = (xi k 2 0 0) * (-(incl k 2 0) ((nu k 2 0) t)) := by
  have h := eq_incl_sub_two k t
  rw [hμ, map_zero] at h
  linear_combination (exp := 1) h

/-- In homological degree `-1` the triply graded homology of the complex of a positive crossing
on two strands vanishes. -/
theorem HHH_positiveHM_subsingleton_neg_one (a j : ℤ) :
    Subsingleton (HHH (positiveHM k 2 0) a j (-1)) := by
  refine HHH_subsingleton_of_forall _ ?_
  intro φ hφ hd
  refine ⟨0, zero_mem _, ?_⟩
  rw [map_zero, sub_zero]
  have hc : φ ∈ (positiveHM k 2 0).hochschildCochain a j (-1) := (Submodule.mem_inf.mp hφ).1
  have hk : (positiveHM k 2 0).koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  have hμ : ∀ I, (mulMap k 2 0) ((fstHM k 2 0) (φ I)) = 0 := by
    intro I
    obtain ⟨χ, -, hχ⟩ := hd
    have h := congrArg (sndHM k 2 0) (congrFun hχ I)
    rw [sndHM_koszulD, LinearMap.compLeft_apply, Function.comp_apply, sndHM_d] at h
    exact h.symm
  have hsnd : ∀ I, (sndHM k 2 0) (φ I) = 0 := fun I =>
    sndHM_eq_zero_of_mem_piece k 2 0 (hc I).1 (by norm_num)
  have hfst : ∀ I, (fstHM k 2 0) (φ I) ∈ soergelPiece k 2 0 (a + 2 * j) := fun I =>
    fstHM_mem_of_mem_piece k 2 0 (hc I).1 rfl
  by_cases h0 : j = 0
  · subst h0
    have hz : φ = 0 := by
      refine fam_ext ?_ ((hc {0}).2 (by decide)) ((hc {1}).2 (by decide))
        ((hc {0, 1}).2 (by decide))
      have h1 := congrArg (fstHM k 2 0) (congrFun hk {0})
      rw [koszulD_zero, fstHM_theta, Pi.zero_apply, map_zero] at h1
      exact ext_HM k 2 0 (by rw [eq_zero_two k h1 (hμ ∅)]; rfl) (by rw [hsnd]; rfl)
    rw [hz]
    exact zero_mem _
  by_cases h1 : j = 1
  · subst h1
    have hp := congrArg (fstHM k 2 0) (congrFun hk {0, 1})
    rw [koszulD_pair, map_sub, fstHM_theta, fstHM_theta, Pi.zero_apply, map_zero, xi_one_eq] at hp
    have hsum : (fstHM k 2 0) (φ {1}) + (fstHM k 2 0) (φ {0}) = 0 :=
      eq_zero_two k (by linear_combination (exp := 1) hp) (by rw [map_add, hμ, hμ, add_zero])
    have ht0 := eq_xi_mul_of_mulMap_eq_zero k (hμ {0})
    have hm : -(incl k 2 0) ((nu k 2 0) ((fstHM k 2 0) (φ {0}))) ∈
        soergelPiece k 2 0 (a + 2 * (1 - 1)) := by
      have h := incl_mem k 2 0 (nu_mem k 2 0 (hfst {0}))
      rw [show a + 2 * 1 - 2 = a + 2 * (1 - 1) by ring] at h
      exact neg_mem h
    refine Submodule.mem_map.mpr
      ⟨fam ((inlHM k 2 0) (-(incl k 2 0) ((nu k 2 0) ((fstHM k 2 0) (φ {0}))))) 0 0 0,
      ?_, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun h => absurd (by norm_num) h)
        (fun _ => fam_zero _ _ _ _) (fun _ => fam_one _ _ _ _) (fun _ => fam_pair _ _ _ _)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact inlHM_mem_piece k 2 0 hm rfl
      · rw [fam_zero]
        exact zero_mem _
      · rw [fam_one]
        exact zero_mem _
      · rw [fam_pair]
        exact zero_mem _
    · refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        exact ((hc ∅).2 (by decide)).symm
      · rw [koszulD_zero, fam_empty, theta_inlHM]
        exact ext_HM k 2 0 (by rw [fstHM_inlHM]; exact ht0.symm) (by rw [sndHM_inlHM, hsnd])
      · rw [koszulD_one, fam_empty, theta_inlHM]
        refine ext_HM k 2 0 ?_ (by rw [sndHM_inlHM, hsnd])
        rw [fstHM_inlHM, xi_one_eq]
        linear_combination (exp := 1) ht0 - hsum
      · rw [koszulD_pair, fam_one, fam_zero, map_zero, map_zero, sub_zero]
        exact ((hc {0, 1}).2 (by decide)).symm
  by_cases h2 : j = 2
  · subst h2
    have ht := eq_xi_mul_of_mulMap_eq_zero k (hμ {0, 1})
    have hm : -(incl k 2 0) ((nu k 2 0) ((fstHM k 2 0) (φ {0, 1}))) ∈
        soergelPiece k 2 0 (a + 2 * (2 - 1)) := by
      have h := incl_mem k 2 0 (nu_mem k 2 0 (hfst {0, 1}))
      rw [show a + 2 * 2 - 2 = a + 2 * (2 - 1) by ring] at h
      exact neg_mem h
    refine Submodule.mem_map.mpr
      ⟨fam 0 0 ((inlHM k 2 0) (-(incl k 2 0) ((nu k 2 0) ((fstHM k 2 0) (φ {0, 1}))))) 0,
      ?_, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
        (fun h => absurd (by norm_num) h) (fun h => absurd (by norm_num) h)
        (fun _ => fam_pair _ _ _ _)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact zero_mem _
      · rw [fam_zero]
        exact zero_mem _
      · rw [fam_one]
        exact inlHM_mem_piece k 2 0 hm rfl
      · rw [fam_pair]
        exact zero_mem _
    · refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        exact ((hc ∅).2 (by decide)).symm
      · rw [koszulD_zero, fam_empty, map_zero]
        exact ((hc {0}).2 (by decide)).symm
      · rw [koszulD_one, fam_empty, map_zero]
        exact ((hc {1}).2 (by decide)).symm
      · rw [koszulD_pair, fam_one, fam_zero, map_zero, sub_zero, theta_inlHM]
        exact ext_HM k 2 0 (by rw [fstHM_inlHM]; exact ht.symm) (by rw [sndHM_inlHM, hsnd])
  · have hz : φ = 0 := by
      funext I
      refine (hc I).2 ?_
      have := card_fin_two I
      omega
    rw [hz]
    exact zero_mem _

/-- In homological degree `0` and Hochschild degree `2` the triply graded homology of the complex
of a positive crossing on two strands vanishes. -/
theorem HHH_positiveHM_subsingleton_two (a : ℤ) :
    Subsingleton (HHH (positiveHM k 2 0) a 2 0) := by
  refine HHH_subsingleton_of_forall _ ?_
  intro φ hφ _
  have hc : φ ∈ (positiveHM k 2 0).hochschildCochain a 2 0 := (Submodule.mem_inf.mp hφ).1
  have hfst : ∀ I, (fstHM k 2 0) (φ I) = 0 := fun I =>
    fstHM_eq_zero_of_mem_piece k 2 0 (hc I).1 (by norm_num)
  have hr : (sndHM k 2 0) (φ {0, 1}) ∈ polyPiece k 2 (a + 2 * 2) :=
    sndHM_mem_of_mem_piece k 2 0 (hc {0, 1}).1 rfl
  refine ⟨fam 0 0 0 ((inlHM k 2 0) ((incl k 2 0) ((sndHM k 2 0) (φ {0, 1})))),
    Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
      (fun _ => fam_zero _ _ _ _) (fun _ => fam_one _ _ _ _) (fun h => absurd rfl h)
    rcases finset_fin_two I with rfl | rfl | rfl | rfl
    · rw [fam_empty]
      exact zero_mem _
    · rw [fam_zero]
      exact zero_mem _
    · rw [fam_one]
      exact zero_mem _
    · rw [fam_pair]
      exact inlHM_mem_piece k 2 0 (incl_mem k 2 0 hr) (by norm_num)
  · rw [LinearMap.mem_ker]
    refine fam_ext ?_ ?_ ?_ ?_
    · rw [koszulD_empty]
      rfl
    · rw [koszulD_zero, fam_empty, map_zero]
      rfl
    · rw [koszulD_one, fam_empty, map_zero]
      rfl
    · rw [koszulD_pair, fam_one, fam_zero, map_zero, map_zero, sub_zero]
      rfl
  · have hz : φ - LinearMap.compLeft (positiveHM k 2 0).d (Finset (Fin 2))
        (fam 0 0 0 ((inlHM k 2 0) ((incl k 2 0) ((sndHM k 2 0) (φ {0, 1}))))) = 0 := by
      rw [sub_eq_zero]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_empty, map_zero]
        exact (hc ∅).2 (by decide)
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_zero, map_zero]
        exact (hc {0}).2 (by decide)
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_one, map_zero]
        exact (hc {1}).2 (by decide)
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_pair, d_inlHM, mulMap_incl]
        exact ext_HM k 2 0 (by rw [fstHM_inrHM, hfst]) (by rw [sndHM_inrHM])
    rw [hz]
    exact zero_mem _

/-- The sum of the four values of a family indexed by the subsets of `{0, 1}`. -/
def sumFam (V : Type) [AddCommGroup V] [Module k V] : (Finset (Fin 2) → V) →ₗ[k] V :=
  LinearMap.proj (R := k) (φ := fun _ : Finset (Fin 2) => V) ∅ +
    LinearMap.proj (R := k) (φ := fun _ : Finset (Fin 2) => V) {0} +
    LinearMap.proj (R := k) (φ := fun _ : Finset (Fin 2) => V) {1} +
    LinearMap.proj (R := k) (φ := fun _ : Finset (Fin 2) => V) {0, 1}

/-- The linear functional on the Koszul cochains of the complex of a positive crossing on two
strands: the sum of the coefficients of the components in `R` of the four values. -/
def lam : (Finset (Fin 2) → (positiveHM k 2 0).carrier) →ₗ[k] k :=
  eps k ∘ₗ sndHM k 2 0 ∘ₗ sumFam k (positiveHM k 2 0).carrier

/-- The functional `λ` evaluated: the sum of the coefficients of the `R`-components of the four
members of a family. -/
theorem lam_apply (φ : Finset (Fin 2) → (positiveHM k 2 0).carrier) :
    lam k φ = eps k ((sndHM k 2 0) (φ ∅) + (sndHM k 2 0) (φ {0}) +
        (sndHM k 2 0) (φ {1}) + (sndHM k 2 0) (φ {0, 1})) := by
  change eps k ((sndHM k 2 0) (φ ∅ + φ {0} + φ {1} + φ {0, 1})) = _
  simp only [map_add]

/-- The functional `λ` vanishes on the Koszul coboundaries of the complex of the positive
crossing. -/
theorem lam_koszulD (χ : Finset (Fin 2) → (positiveHM k 2 0).carrier) :
    lam k ((positiveHM k 2 0).koszulD χ) = 0 := by
  rw [lam_apply, sndHM_koszulD, sndHM_koszulD, sndHM_koszulD, sndHM_koszulD, add_zero, add_zero,
    add_zero, map_zero]

/-- The functional `λ` on the image of a family under the differential of the complex of the
positive crossing. -/
theorem lam_compLeft_d (ψ : Finset (Fin 2) → (positiveHM k 2 0).carrier) :
    lam k (LinearMap.compLeft (positiveHM k 2 0).d (Finset (Fin 2)) ψ) =
      eps k ((mulMap k 2 0) ((fstHM k 2 0) (ψ ∅) + (fstHM k 2 0) (ψ {0}) +
          (fstHM k 2 0) (ψ {1}) + (fstHM k 2 0) (ψ {0, 1}))) := by
  rw [lam_apply]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, sndHM_d, map_add]

/-- The multiplication map sends the elements of `R ⊗ R` killed by `x ⊗ 1 - 1 ⊗ x` to polynomials
whose coefficients add up to zero. -/
theorem eps_mulMap_eq_zero
    {t : MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k}
        (ht : (xi k 2 0 0) * t = 0) :
    eps k ((mulMap k 2 0) t) = 0 := by
  rw [mulMap_eq_two k ht, eps_X_sub_X_mul]

/-- In homological degree `0` and Hochschild degree `0` the triply graded homology of the complex
of a positive crossing on two strands is free of rank one in every even internal degree
`2 d ≥ 0`. -/
theorem HHH_positiveHM_nonempty_linearEquiv_zero (d : ℕ) :
    Nonempty (HHH (positiveHM k 2 0) (2 * (d : ℤ)) 0 0 ≃ₗ[k] k) := by
  refine HHH_nonempty_linearEquiv (positiveHM k 2 0) (lam k) ?_ ?_ ?_
    (fam ((inrHM k 2 0) (X 1 ^ d)) 0 0 0) ?_ ?_ ?_
  · rintro φ ⟨χ, -, rfl⟩
    exact lam_koszulD k χ
  · intro ψ hψ
    have hc : ψ ∈ (positiveHM k 2 0).hochschildCochain (2 * (d : ℤ)) 0 (0 - 1) :=
      (Submodule.mem_inf.mp hψ).1
    have hk : (positiveHM k 2 0).koszulD ψ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hψ).2
    have h1 := congrArg (fstHM k 2 0) (congrFun hk {0})
    rw [koszulD_zero, fstHM_theta, Pi.zero_apply, map_zero] at h1
    rw [lam_compLeft_d, (hc {0}).2 (by decide), (hc {1}).2 (by decide),
      (hc {0, 1}).2 (by decide), map_zero, add_zero, add_zero, add_zero]
    exact eps_mulMap_eq_zero k h1
  · intro φ hφ hlam
    have hc : φ ∈ (positiveHM k 2 0).hochschildCochain (2 * (d : ℤ)) 0 0 :=
      (Submodule.mem_inf.mp hφ).1
    have hfst : ∀ I, (fstHM k 2 0) (φ I) = 0 := fun I =>
      fstHM_eq_zero_of_mem_piece k 2 0 (hc I).1 (by norm_num)
    have hr : (sndHM k 2 0) (φ ∅) ∈ polyPiece k 2 (2 * (d : ℤ)) := by
      have h := sndHM_mem_of_mem_piece k 2 0 (hc ∅).1 rfl
      rwa [show 2 * (d : ℤ) + 2 * 0 = 2 * (d : ℤ) by ring] at h
    rw [lam_apply, (hc {0}).2 (by decide), (hc {1}).2 (by decide), (hc {0, 1}).2 (by decide),
      map_zero, add_zero, add_zero, add_zero] at hlam
    obtain ⟨c, hc', hrc⟩ := exists_eq_X_sub_X_mul k hr hlam
    have hη : (unitMap k 2 0) c ∈ soergelPiece k 2 0 (2 * (d : ℤ) + 2 * 0) := by
      have h := unitMap_mem_soergelPiece k 2 0 hc'
      rwa [show 2 * (d : ℤ) - 2 + 2 = 2 * (d : ℤ) + 2 * 0 by ring] at h
    refine ⟨fam ((inlHM k 2 0) ((unitMap k 2 0) c)) 0 0 0, Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun h => absurd rfl h)
        (fun _ => fam_zero _ _ _ _) (fun _ => fam_one _ _ _ _) (fun _ => fam_pair _ _ _ _)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact inlHM_mem_piece k 2 0 hη (by norm_num)
      · rw [fam_zero]
        exact zero_mem _
      · rw [fam_one]
        exact zero_mem _
      · rw [fam_pair]
        exact zero_mem _
    · rw [LinearMap.mem_ker]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        rfl
      · rw [koszulD_zero, fam_empty, theta_inlHM, xi_mul_unitMap, map_zero]
        rfl
      · rw [koszulD_one, fam_empty, theta_inlHM, xi_mul_unitMap, map_zero]
        rfl
      · rw [koszulD_pair, fam_one, fam_zero, map_zero, map_zero, sub_zero]
        rfl
    · have hz : φ - LinearMap.compLeft (positiveHM k 2 0).d (Finset (Fin 2))
          (fam ((inlHM k 2 0) ((unitMap k 2 0) c)) 0 0 0) = 0 := by
        rw [sub_eq_zero]
        refine fam_ext ?_ ?_ ?_ ?_
        · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_empty, d_inlHM,
            mulMap_unitMap_two]
          exact ext_HM k 2 0 (by rw [fstHM_inrHM, hfst])
            (by rw [sndHM_inrHM, hrc, mul_comm])
        · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_zero, map_zero]
          exact (hc {0}).2 (by decide)
        · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_one, map_zero]
          exact (hc {1}).2 (by decide)
        · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_pair, map_zero]
          exact (hc {0, 1}).2 (by decide)
      rw [hz]
      exact zero_mem _
  · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun h => absurd rfl h)
        (fun _ => fam_zero _ _ _ _) (fun _ => fam_one _ _ _ _) (fun _ => fam_pair _ _ _ _)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        refine inrHM_mem_piece k 2 0 ?_ rfl
        rw [show 2 * (d : ℤ) + 2 * 0 = 2 * (d : ℤ) by ring]
        exact X_pow_mem_polyPiece k 2 1 d
      · rw [fam_zero]
        exact zero_mem _
      · rw [fam_one]
        exact zero_mem _
      · rw [fam_pair]
        exact zero_mem _
    · rw [LinearMap.mem_ker]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        rfl
      · rw [koszulD_zero, fam_empty, theta_inrHM]
        rfl
      · rw [koszulD_one, fam_empty, theta_inrHM]
        rfl
      · rw [koszulD_pair, fam_one, fam_zero, map_zero, map_zero, sub_zero]
        rfl
  · have hz : LinearMap.compLeft (positiveHM k 2 0).d (Finset (Fin 2))
        (fam ((inrHM k 2 0) (X 1 ^ d)) 0 0 0) = 0 := by
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_empty, d_inrHM]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_zero, map_zero]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_one, map_zero]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_pair, map_zero]
        rfl
    rw [hz]
    exact zero_mem _
  · rw [lam_apply, fam_empty, fam_zero, fam_one, fam_pair, sndHM_inrHM, map_zero, add_zero,
      add_zero, add_zero, eps_X_pow]

/-- In homological degree `0` and Hochschild degree `1` the triply graded homology of the complex
of a positive crossing on two strands is free of rank one in every even internal degree
`2 d - 2 ≥ -2`. -/
theorem HHH_positiveHM_nonempty_linearEquiv_one (d : ℕ) :
    Nonempty (HHH (positiveHM k 2 0) (2 * (d : ℤ) - 2) 1 0 ≃ₗ[k] k) := by
  refine HHH_nonempty_linearEquiv (positiveHM k 2 0) (lam k) ?_ ?_ ?_
    (fam 0 ((inrHM k 2 0) (X 1 ^ d)) 0 0) ?_ ?_ ?_
  · rintro φ ⟨χ, -, rfl⟩
    exact lam_koszulD k χ
  · intro ψ hψ
    have hc : ψ ∈ (positiveHM k 2 0).hochschildCochain (2 * (d : ℤ) - 2) 1 (0 - 1) :=
      (Submodule.mem_inf.mp hψ).1
    have hk : (positiveHM k 2 0).koszulD ψ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hψ).2
    have hp := congrArg (fstHM k 2 0) (congrFun hk {0, 1})
    rw [koszulD_pair, map_sub, fstHM_theta, fstHM_theta, Pi.zero_apply, map_zero, xi_one_eq] at hp
    rw [lam_compLeft_d, (hc ∅).2 (by decide), (hc {0, 1}).2 (by decide), map_zero, zero_add,
      add_zero]
    exact eps_mulMap_eq_zero k (by linear_combination (exp := 1) hp)
  · intro φ hφ hlam
    have hc : φ ∈ (positiveHM k 2 0).hochschildCochain (2 * (d : ℤ) - 2) 1 0 :=
      (Submodule.mem_inf.mp hφ).1
    have hfst : ∀ I, (fstHM k 2 0) (φ I) = 0 := fun I =>
      fstHM_eq_zero_of_mem_piece k 2 0 (hc I).1 (by norm_num)
    have hr : ∀ I, (sndHM k 2 0) (φ I) ∈ polyPiece k 2 (2 * (d : ℤ)) := by
      intro I
      have h := sndHM_mem_of_mem_piece k 2 0 (hc I).1 rfl
      rwa [show 2 * (d : ℤ) - 2 + 2 * 1 = 2 * (d : ℤ) by ring] at h
    rw [lam_apply, (hc ∅).2 (by decide), (hc {0, 1}).2 (by decide), map_zero, zero_add,
      add_zero] at hlam
    obtain ⟨c, hc', hrc⟩ := exists_eq_X_sub_X_mul k (add_mem (hr {0}) (hr {1})) hlam
    have hη : (unitMap k 2 0) c ∈ soergelPiece k 2 0 (2 * (d : ℤ) - 2 + 2 * 1) := by
      have h := unitMap_mem_soergelPiece k 2 0 hc'
      rwa [show 2 * (d : ℤ) - 2 + 2 = 2 * (d : ℤ) - 2 + 2 * 1 by ring] at h
    have hι : (incl k 2 0) ((sndHM k 2 0) (φ {0})) ∈
        soergelPiece k 2 0 (2 * (d : ℤ) - 2 + 2 * 1) := by
      have h := incl_mem k 2 0 (hr {0})
      rwa [show 2 * (d : ℤ) = 2 * (d : ℤ) - 2 + 2 * 1 by ring] at h
    refine ⟨fam 0 ((inlHM k 2 0) ((incl k 2 0) ((sndHM k 2 0) (φ {0}))))
        ((inlHM k 2 0) ((unitMap k 2 0) c) -
        (inlHM k 2 0) ((incl k 2 0) ((sndHM k 2 0) (φ {0})))) 0,
      Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => fam_pair _ _ _ _)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact zero_mem _
      · rw [fam_zero]
        exact inlHM_mem_piece k 2 0 hι (by norm_num)
      · rw [fam_one]
        exact sub_mem (inlHM_mem_piece k 2 0 hη (by norm_num))
          (inlHM_mem_piece k 2 0 hι (by norm_num))
      · rw [fam_pair]
        exact zero_mem _
    · rw [LinearMap.mem_ker]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        rfl
      · rw [koszulD_zero, fam_empty, map_zero]
        rfl
      · rw [koszulD_one, fam_empty, map_zero]
        rfl
      · rw [koszulD_pair, fam_one, fam_zero]
        refine ext_HM k 2 0 ?_ ?_
        · rw [Pi.zero_apply, map_zero, map_sub, fstHM_theta, fstHM_theta, map_sub, fstHM_inlHM,
            fstHM_inlHM, xi_one_eq]
          have h := xi_mul_unitMap k 2 0 0 c
          linear_combination (exp := 1) h
        · rw [Pi.zero_apply, map_zero, map_sub, sndHM_theta, sndHM_theta, sub_zero]
    · have hz : φ - LinearMap.compLeft (positiveHM k 2 0).d (Finset (Fin 2))
          (fam 0 ((inlHM k 2 0) ((incl k 2 0) ((sndHM k 2 0) (φ {0}))))
            ((inlHM k 2 0) ((unitMap k 2 0) c) -
            (inlHM k 2 0) ((incl k 2 0) ((sndHM k 2 0) (φ {0})))) 0) = 0 := by
        rw [sub_eq_zero]
        refine fam_ext ?_ ?_ ?_ ?_
        · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_empty, map_zero]
          exact (hc ∅).2 (by decide)
        · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_zero, d_inlHM, mulMap_incl]
          exact ext_HM k 2 0 (by rw [fstHM_inrHM, hfst]) (by rw [sndHM_inrHM])
        · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_one, map_sub, d_inlHM, d_inlHM,
            mulMap_incl, mulMap_unitMap_two]
          refine ext_HM k 2 0 ?_ ?_
          · rw [map_sub, fstHM_inrHM, fstHM_inrHM, sub_zero, hfst]
          · rw [map_sub, sndHM_inrHM, sndHM_inrHM]
            linear_combination hrc
        · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_pair, map_zero]
          exact (hc {0, 1}).2 (by decide)
      rw [hz]
      exact zero_mem _
  · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => fam_pair _ _ _ _)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact zero_mem _
      · rw [fam_zero]
        refine inrHM_mem_piece k 2 0 ?_ rfl
        rw [show 2 * (d : ℤ) - 2 + 2 * 1 = 2 * (d : ℤ) by ring]
        exact X_pow_mem_polyPiece k 2 1 d
      · rw [fam_one]
        exact zero_mem _
      · rw [fam_pair]
        exact zero_mem _
    · rw [LinearMap.mem_ker]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        rfl
      · rw [koszulD_zero, fam_empty, map_zero]
        rfl
      · rw [koszulD_one, fam_empty, map_zero]
        rfl
      · rw [koszulD_pair, fam_one, fam_zero, map_zero, theta_inrHM, sub_zero]
        rfl
  · have hz : LinearMap.compLeft (positiveHM k 2 0).d (Finset (Fin 2))
        (fam 0 ((inrHM k 2 0) (X 1 ^ d)) 0 0) = 0 := by
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_empty, map_zero]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_zero, d_inrHM]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_one, map_zero]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_pair, map_zero]
        rfl
    rw [hz]
    exact zero_mem _
  · rw [lam_apply, fam_empty, fam_zero, fam_one, fam_pair, sndHM_inrHM, map_zero, zero_add,
      add_zero, add_zero, eps_X_pow]

/-- The triply graded homology of the complex of a positive crossing on two strands, in the
normalisation of Hogancamp and Mellit, vanishes outside homological degree `0`, Hochschild
degrees `0` and `1` and the internal degrees `a` with `a + 2 j` even and nonnegative. -/
theorem HHH_positiveHM_subsingleton {a j b : ℤ}
    (h : ¬(b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a)) :
    Subsingleton (HHH (positiveHM k 2 0) a j b) := by
  by_cases hb1 : b = -1
  · subst hb1
    exact HHH_positiveHM_subsingleton_neg_one k a j
  by_cases hb0 : b = 0
  · subst hb0
    by_cases hj2 : j = 2
    · subst hj2
      exact HHH_positiveHM_subsingleton_two k a
    by_cases hj : j = 0 ∨ j = 1
    · refine HHH_subsingleton_of_piece _ (positiveHM_piece_eq_bot_of_polyPiece k 2 0 ?_)
      by_cases ha : 0 ≤ a + 2 * j
      · have hodd : Odd (a + 2 * j) := by
          have hne : ¬Even a := fun hev => h ⟨rfl, hj, ha, hev⟩
          rw [Int.not_even_iff_odd] at hne
          exact hne.add_even (even_two_mul j)
        exact polyPiece_eq_bot_of_odd k 2 hodd
      · exact polyPiece_eq_bot_of_neg k 2 (not_le.mp ha)
    · refine HHH_subsingleton_of_cochain _ ?_
      by_cases hneg : j < 0
      · exact hochschildCochain_eq_bot_of_neg _ a hneg 0
      · exact hochschildCochain_eq_bot_of_gt _ a (by push_cast; omega) 0
  · exact HHH_subsingleton_of_piece _ (positiveHM_piece_eq_bot k 2 0 hb1 hb0)

/-- The triply graded homology of the complex of a positive crossing on two strands, in the
normalisation of Hogancamp and Mellit, is free of rank one in homological degree `0`, Hochschild
degree `0` or `1` and every internal degree `a` with `a + 2 j` even and nonnegative. -/
theorem HHH_positiveHM_nonempty_linearEquiv {a j : ℤ} (hj : j = 0 ∨ j = 1)
    (ha : 0 ≤ a + 2 * j) (hev : Even a) :
    Nonempty (HHH (positiveHM k 2 0) a j 0 ≃ₗ[k] k) := by
  obtain ⟨c, hc⟩ := hev
  rcases hj with rfl | rfl
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
    have h2 : a = 2 * (d : ℤ) := by omega
    subst h2
    exact HHH_positiveHM_nonempty_linearEquiv_zero k d
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c + 1 by omega)
    have h2 : a = 2 * (d : ℤ) - 2 := by omega
    subst h2
    exact HHH_positiveHM_nonempty_linearEquiv_one k d

/-- **The triply graded homology of one positive crossing on two strands**, in the normalisation
of Hogancamp and Mellit: it is free of rank one in the tridegrees `Q^a A^j T^0` with `j = 0, 1`
and `a + 2 j` even and nonnegative, and zero elsewhere. In the variables `q = Q²`, `a = A Q⁻²`
this is the series `(1 + a) / (1 - q)` of the unknot, without any shift. -/
theorem finrank_HHH_positiveHM [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (positiveHM k 2 0) a j b) =
      if b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, hj, ha, hev⟩ := h
    obtain ⟨e⟩ := HHH_positiveHM_nonempty_linearEquiv k hj ha hev
    rw [e.finrank_eq, Module.finrank_self]
  · have := HHH_positiveHM_subsingleton k h
    exact Module.finrank_zero_of_subsingleton

/-- The triply graded homology of the complex of the positive crossing on two strands is free
in every tridegree. -/
theorem free_HHH_positiveHM (a j b : ℤ) : Module.Free k (HHH (positiveHM k 2 0) a j b) := by
  by_cases h : b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a
  · obtain ⟨rfl, hj, ha, hev⟩ := h
    obtain ⟨e⟩ := HHH_positiveHM_nonempty_linearEquiv k hj ha hev
    exact Module.Free.of_equiv e.symm
  · have := HHH_positiveHM_subsingleton k h
    infer_instance

/-- The triply graded homology of the complex of the positive crossing on two strands is
finitely generated in every tridegree. -/
theorem finite_HHH_positiveHM (a j b : ℤ) : Module.Finite k (HHH (positiveHM k 2 0) a j b) := by
  by_cases h : b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a
  · obtain ⟨rfl, hj, ha, hev⟩ := h
    obtain ⟨e⟩ := HHH_positiveHM_nonempty_linearEquiv k hj ha hev
    exact Module.Finite.equiv e.symm
  · have := HHH_positiveHM_subsingleton k h
    infer_instance

/-- The Rouquier complex of the word `σ_1` on two strands is homotopy equivalent to the complex
of a positive crossing. -/
theorem rouquierHM_crossing_homotopyEquivalent :
    (rouquierHM k 2 [(0, true)]).HomotopyEquivalent (positiveHM k 2 0) :=
  (BimoduleComplex.HtpyEquiv.rightUnit (positiveHM k 2 0)).homotopyEquivalent

/-- **The triply graded homology of the braid `σ_1` on two strands**, in the normalisation of
Hogancamp and Mellit, is that of the unknot, without any shift: free of rank one in the
tridegrees `Q^a A^j T^0` with `j = 0, 1` and `a + 2 j` even and nonnegative, and zero
elsewhere. -/
theorem finrank_HHH_rouquierHM_crossing [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true)]) a j b) =
      if b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0 := by
  rw [(rouquierHM_crossing_homotopyEquivalent k).finrank_HHH_eq a j b, finrank_HHH_positiveHM]

/-- The triply graded homology of the Rouquier complex of `σ_1` on two strands is finitely
generated in every tridegree. -/
theorem finite_HHH_rouquierHM_crossing (a j b : ℤ) :
    Module.Finite k (HHH (rouquierHM k 2 [(0, true)]) a j b) := by
  obtain ⟨e⟩ := (rouquierHM_crossing_homotopyEquivalent k).nonempty_linearEquiv_HHH a j b
  have := finite_HHH_positiveHM k a j b
  exact Module.Finite.equiv e.symm

/-- The ranks of the triply graded homology of the braid `σ_1` on two strands over the
integers, for the module structure of an abelian group. -/
theorem finrank_HHH_rouquierHM_crossing_int (a j b : ℤ) :
    Module.finrank ℤ (HHH (rouquierHM ℤ 2 [(0, true)]) a j b) =
      if b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0 := by
  convert finrank_HHH_rouquierHM_crossing ℤ a j b
  · rfl
  · exact Subsingleton.elim _ _

end Two

section NegComplex

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The component in `R` of an element of the complex of a negative crossing. -/
def fstN : (negativeHM k n i).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  LinearMap.fst k (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)

/-- The component in `B_i(1)` of an element of the complex of a negative crossing. -/
def sndN : (negativeHM k n i).carrier →ₗ[k]
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  LinearMap.snd k (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)

/-- The inclusion of `R` into the complex of a negative crossing. -/
def inlN : MvPolynomial (Fin n) k →ₗ[k] (negativeHM k n i).carrier :=
  LinearMap.inl k (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)

/-- The inclusion of `B_i(1)` into the complex of a negative crossing. -/
def inrN : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
    (negativeHM k n i).carrier :=
  LinearMap.inr k (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)

/-- The `R`-component of an element of the `R`-term. -/
theorem fstN_inlN (f : MvPolynomial (Fin n) k) : fstN k n i (inlN k n i f) = f := rfl

/-- The `B`-component of an element of the `R`-term vanishes. -/
theorem sndN_inlN (f : MvPolynomial (Fin n) k) : sndN k n i (inlN k n i f) = 0 := rfl

/-- The `R`-component of an element of the `B`-term vanishes. -/
theorem fstN_inrN (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    fstN k n i (inrN k n i t) = 0 := rfl

/-- The `B`-component of an element of the `B`-term. -/
theorem sndN_inrN (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    sndN k n i (inrN k n i t) = t := rfl

/-- An element of the complex of the negative crossing is determined by its two components. -/
theorem ext_N {m m' : (negativeHM k n i).carrier} (h1 : fstN k n i m = fstN k n i m')
    (h2 : sndN k n i m = sndN k n i m') : m = m' :=
  Prod.ext h1 h2

/-- The differential of the complex of the negative crossing has no `R`-component. -/
theorem fstN_d (m : (negativeHM k n i).carrier) : fstN k n i ((negativeHM k n i).d m) = 0 :=
  rfl

/-- The `B`-component of the differential of the complex of the negative crossing is the map
`c ↦ c (x_lo ⊗ 1 - 1 ⊗ x_hi)` applied to the `R`-component. -/
theorem sndN_d (m : (negativeHM k n i).carrier) :
    sndN k n i ((negativeHM k n i).d m) = unitMap k n i (fstN k n i m) := by
  change unitMap k n i (fstN k n i m) + (((1 : ℤ).negOnePow : ℤ) : k) •
    (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) = _
  rw [smul_zero, add_zero]

/-- The operator `m ↦ x_j m - m x_j` vanishes on the `R`-component of the complex of the
negative crossing. -/
theorem fstN_theta (j : Fin n) (m : (negativeHM k n i).carrier) :
    fstN k n i ((negativeHM k n i).theta j m) = 0 := by
  change X j * fstN k n i m - X j * fstN k n i m = 0
  rw [sub_self]

/-- The operator `m ↦ x_j m - m x_j` on the `B`-component of the complex of the negative
crossing. -/
theorem sndN_theta (j : Fin n) (m : (negativeHM k n i).carrier) :
    sndN k n i ((negativeHM k n i).theta j m) = xi k n i j * sndN k n i m := by
  rw [xi, sub_mul]
  rfl

/-- The bigraded parts of the complex of the negative crossing in terms of the two components:
`R` sits in homological degree `0` and `B` in homological degree `1`. -/
theorem mem_negativeHM_piece_iff (a b : ℤ) (m : (negativeHM k n i).carrier) :
    m ∈ (negativeHM k n i).piece a b ↔
      fstN k n i m ∈ (if b = 0 then polyPiece k n a else ⊥) ∧
        sndN k n i m ∈ (if b = 1 then soergelPiece k n i (a + 2) else ⊥) := by
  change fstN k n i m ∈ (if b = 0 then polyPiece k n a else ⊥) ∧
    sndN k n i m ∈ (if b - 1 = 0 then soergelPiece k n i (a - -1 + 1) else ⊥) ↔ _
  rw [sub_neg_eq_add, show a + 1 + 1 = a + 2 by ring]
  simp only [sub_eq_zero]

/-- The multiplication map kills the components in `B_i(1)` of the Koszul coboundaries of the
complex of a negative crossing. -/
theorem mulMap_sndN_koszulD (φ : Finset (Fin n) → (negativeHM k n i).carrier)
    (I : Finset (Fin n)) : mulMap k n i (sndN k n i ((negativeHM k n i).koszulD φ I)) = 0 := by
  rw [BimoduleComplex.koszulD_apply, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_zsmul, map_zsmul, sndN_theta, mulMap_xi_mul, smul_zero]

/-- Outside homological degree `0` the `R`-component of a homogeneous element of the complex
of the negative crossing vanishes. -/
theorem fstN_eq_zero_of_mem_piece {a b : ℤ} {m : (negativeHM k n i).carrier}
    (hm : m ∈ (negativeHM k n i).piece a b) (hb : b ≠ 0) : fstN k n i m = 0 := by
  have h := ((mem_negativeHM_piece_iff k n i a b m).mp hm).1
  rwa [if_neg hb, Submodule.mem_bot] at h

/-- The `B`-component of an element of homological degree `1` and internal degree `a` of the
complex of the negative crossing has degree `a + 2`. -/
theorem sndN_mem_of_mem_piece {a b : ℤ} {m : (negativeHM k n i).carrier}
    (hm : m ∈ (negativeHM k n i).piece a b) (hb : b = 1) :
    sndN k n i m ∈ soergelPiece k n i (a + 2) := by
  have h := ((mem_negativeHM_piece_iff k n i a b m).mp hm).2
  rwa [if_pos hb] at h

/-- Outside homological degree `1` the `B`-component of a homogeneous element of the complex
of the negative crossing vanishes. -/
theorem sndN_eq_zero_of_mem_piece {a b : ℤ} {m : (negativeHM k n i).carrier}
    (hm : m ∈ (negativeHM k n i).piece a b) (hb : b ≠ 1) : sndN k n i m = 0 := by
  have h := ((mem_negativeHM_piece_iff k n i a b m).mp hm).2
  rwa [if_neg hb, Submodule.mem_bot] at h

/-- A homogeneous polynomial, placed in the `R`-term, is homogeneous of homological degree `0`. -/
theorem inlN_mem_piece {a b : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n a)
    (hb : b = 0) : inlN k n i f ∈ (negativeHM k n i).piece a b := by
  rw [mem_negativeHM_piece_iff, fstN_inlN, sndN_inlN, if_pos hb]
  exact ⟨hf, zero_mem _⟩

/-- A homogeneous element of `B` of degree `a + 2`, placed in the `B`-term, is homogeneous of
internal degree `a` and homological degree `1`. -/
theorem inrN_mem_piece {a b : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ soergelPiece k n i (a + 2)) (hb : b = 1) :
    inrN k n i t ∈ (negativeHM k n i).piece a b := by
  rw [mem_negativeHM_piece_iff, fstN_inrN, sndN_inrN, if_pos hb]
  exact ⟨zero_mem _, ht⟩

/-- The complex of the negative crossing vanishes outside the homological degrees `0` and `1`. -/
theorem negativeHM_piece_eq_bot {a b : ℤ} (h0 : b ≠ 0) (h1 : b ≠ 1) :
    (negativeHM k n i).piece a b = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_bot]
  exact ext_N k n i (by rw [fstN_eq_zero_of_mem_piece k n i hm h0, map_zero])
    (by rw [sndN_eq_zero_of_mem_piece k n i hm h1, map_zero])

/-- In homological degree `1` the complex of the negative crossing vanishes in the internal
degrees in which the bimodule `B` does. -/
theorem negativeHM_piece_eq_bot_of_soergelPiece {a : ℤ} (h : soergelPiece k n i (a + 2) = ⊥) :
    (negativeHM k n i).piece a 1 = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_bot]
  have h2 := sndN_mem_of_mem_piece k n i hm rfl
  rw [h, Submodule.mem_bot] at h2
  exact ext_N k n i (by rw [fstN_eq_zero_of_mem_piece k n i hm (by norm_num), map_zero])
    (by rw [h2, map_zero])

/-- The operators `m ↦ x_j m - m x_j` vanish on the `R`-term. -/
theorem theta_inlN (j : Fin n) (f : MvPolynomial (Fin n) k) :
    (negativeHM k n i).theta j (inlN k n i f) = 0 :=
  ext_N k n i (by rw [fstN_theta, map_zero])
    (by rw [sndN_theta, sndN_inlN, mul_zero, map_zero])

/-- The operator `m ↦ x_j m - m x_j` on the `B`-term. -/
theorem theta_inrN (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (negativeHM k n i).theta j (inrN k n i t) = inrN k n i (xi k n i j * t) :=
  ext_N k n i (by rw [fstN_theta, fstN_inrN])
    (by rw [sndN_theta, sndN_inrN, sndN_inrN])

/-- The differential of the complex of the negative crossing on the `R`-term is the map
`c ↦ c (x_lo ⊗ 1 - 1 ⊗ x_hi)`. -/
theorem d_inlN (f : MvPolynomial (Fin n) k) :
    (negativeHM k n i).d (inlN k n i f) = inrN k n i (unitMap k n i f) :=
  ext_N k n i (by rw [fstN_d, fstN_inrN])
    (by rw [sndN_d, fstN_inlN, sndN_inrN])

/-- The differential of the complex of the negative crossing vanishes on the `B`-term. -/
theorem d_inrN (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (negativeHM k n i).d (inrN k n i t) = 0 :=
  ext_N k n i (by rw [fstN_d, map_zero])
    (by rw [sndN_d, fstN_inrN, map_zero, map_zero])

/-- The part of `R ⊗ R` over the invariants of a degree that cannot be written as a sum of two
degrees of nonzero polynomials is zero. -/
theorem soergelPiece_eq_bot {a : ℤ}
    (h : ∀ p : ℤ, polyPiece k n p = ⊥ ∨ polyPiece k n (a - p) = ⊥) :
    soergelPiece k n i a = ⊥ := by
  rw [eq_bot_iff, soergelPiece, Submodule.span_le]
  rintro _ ⟨p, f, g, hf, hg, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  rcases h p with h1 | h1
  · rw [h1, Submodule.mem_bot] at hf
    rw [hf, zero_tmul]
  · rw [h1, Submodule.mem_bot] at hg
    rw [hg, tmul_zero]

/-- The bimodule `R ⊗ R` over the invariants has no elements of odd degree. -/
theorem soergelPiece_eq_bot_of_odd {a : ℤ} (ha : Odd a) : soergelPiece k n i a = ⊥ := by
  refine soergelPiece_eq_bot k n i fun p => ?_
  by_cases hp : Odd p
  · exact Or.inl (polyPiece_eq_bot_of_odd k n hp)
  · rw [Int.not_odd_iff_even] at hp
    exact Or.inr (polyPiece_eq_bot_of_odd k n (ha.sub_even hp))

/-- The bimodule `R ⊗ R` over the invariants has no elements of negative degree. -/
theorem soergelPiece_eq_bot_of_neg {a : ℤ} (ha : a < 0) : soergelPiece k n i a = ⊥ := by
  refine soergelPiece_eq_bot k n i fun p => ?_
  by_cases hp : p < 0
  · exact Or.inl (polyPiece_eq_bot_of_neg k n hp)
  · exact Or.inr (polyPiece_eq_bot_of_neg k n (by omega))

/-- A central element of `R ⊗ R` over the invariants is the image of a polynomial under the map
`1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
theorem unitMap_nu_of_xi_mul_eq_zero
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : xi k n i (lo n i) * t = 0) : unitMap k n i (nu k n i t) = t := by
  have h1 : xi k n i (lo n i) * (t - unitMap k n i (nu k n i t)) = 0 := by
    have h := xi_mul_unitMap k n i (lo n i) (nu k n i t)
    linear_combination (exp := 1) ht - h
  have h2 : mulMap k n i (t - unitMap k n i (nu k n i t)) = 0 := by
    rw [map_sub, mulMap_unitMap, mulMap_eq_of_xi_mul_eq_zero k n i ht]
    ring
  have h3 := eq_zero_of_xi_mul_eq_zero k n i h1 h2
  exact (sub_eq_zero.mp h3).symm

/-- In homological degree `0` the triply graded homology of the complex of a negative crossing
vanishes: the map `1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi` is injective on Hochschild cohomology. -/
theorem HHH_negativeHM_subsingleton_zero (a j : ℤ) :
    Subsingleton (HHH (negativeHM k n i) a j 0) := by
  refine HHH_subsingleton_of_forall _ ?_
  intro φ hφ hd
  have hc : φ ∈ (negativeHM k n i).hochschildCochain a j 0 := (Submodule.mem_inf.mp hφ).1
  have hz : φ = 0 := by
    funext I
    obtain ⟨χ, -, hχ⟩ := hd
    have h := congrArg (mulMap k n i) (congrArg (sndN k n i) (congrFun hχ I))
    rw [mulMap_sndN_koszulD, LinearMap.compLeft_apply, Function.comp_apply, sndN_d,
      mulMap_unitMap] at h
    have h0 : fstN k n i (φ I) = 0 :=
      (isRegular_X_sub_X (lo_ne_hi n i)).left (by
        change (X (lo n i) - X (hi n i)) * _ = (X (lo n i) - X (hi n i)) * 0
        rw [mul_zero, mul_comm]
        exact h.symm)
    exact ext_N k n i (by rw [h0]; rfl)
      (by rw [sndN_eq_zero_of_mem_piece k n i (hc I).1 (by norm_num)]; rfl)
  refine ⟨0, zero_mem _, ?_⟩
  rw [hz, map_zero, sub_zero]
  exact zero_mem _

end NegComplex

section NegTwo

open BimoduleComplex

variable (k : Type) [CommRing k]


/-- On two strands, an element `t` of `B` killed by `x_0 ⊗ 1 - 1 ⊗ x_0` is
`ν(t) (x_0 ⊗ 1 - 1 ⊗ x_1)`. -/
theorem unitMap_nu_two {t : MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k}
    (ht : (xi k 2 0 0) * t = 0) : (unitMap k 2 0) ((nu k 2 0) t) = t :=
  unitMap_nu_of_xi_mul_eq_zero k 2 0 (by rw [lo_two]; exact ht)

/-- The sum of the coefficients of a multiple of `x_0 - x_1` vanishes. -/
theorem eps_mul_X_sub_X (c : MvPolynomial (Fin 2) k) : eps k (c * (X 0 - X 1)) = 0 := by
  rw [mul_comm, eps_X_sub_X_mul]

/-- An element of `R ⊗ R` of degree `2 d` whose image under the multiplication map has
coefficients adding up to zero is the sum of the image of a polynomial under the map
`1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi` and of a multiple of `x ⊗ 1 - 1 ⊗ x`. -/
theorem exists_eq_unitMap_add_xi_mul {d : ℕ}
    {t : MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k}
    (ht : t ∈ soergelPiece k 2 0 (2 * (d : ℤ))) (h : eps k ((mulMap k 2 0) t) = 0) :
    ∃ r ∈ polyPiece k 2 (2 * (d : ℤ) - 2), ∃ m ∈ soergelPiece k 2 0 (2 * (d : ℤ) - 2),
      t = (unitMap k 2 0) r + (xi k 2 0 0) * m := by
  obtain ⟨r, hr, hμ⟩ := exists_eq_X_sub_X_mul k (mulMap_mem_polyPiece k 2 0 ht) h
  have hδ : (mulMap k 2 0) (t - (unitMap k 2 0) r) = 0 := by
    rw [map_sub, mulMap_unitMap_two, hμ]
    ring
  have hmem : t - (unitMap k 2 0) r ∈ soergelPiece k 2 0 (2 * (d : ℤ)) := by
    have h2 := unitMap_mem_soergelPiece k 2 0 hr
    rw [sub_add_cancel] at h2
    exact sub_mem ht h2
  refine ⟨r, hr, -(incl k 2 0) ((nu k 2 0) (t - (unitMap k 2 0) r)),
    neg_mem (incl_mem k 2 0 (nu_mem k 2 0 hmem)), ?_⟩
  have h3 := eq_xi_mul_of_mulMap_eq_zero k hδ
  linear_combination (exp := 1) h3

/-- In homological degree `1` and Hochschild degree `0` the triply graded homology of the complex
of a negative crossing on two strands vanishes. -/
theorem HHH_negativeHM_subsingleton_one_zero (a : ℤ) :
    Subsingleton (HHH (negativeHM k 2 0) a 0 1) := by
  refine HHH_subsingleton_of_forall _ ?_
  intro φ hφ _
  have hc : φ ∈ (negativeHM k 2 0).hochschildCochain a 0 1 := (Submodule.mem_inf.mp hφ).1
  have hk : (negativeHM k 2 0).koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  have hfst : ∀ I, (fstN k 2 0) (φ I) = 0 := fun I =>
    fstN_eq_zero_of_mem_piece k 2 0 (hc I).1 (by norm_num)
  have ht : (sndN k 2 0) (φ ∅) ∈ soergelPiece k 2 0 (a + 2 * 0 + 2) :=
    sndN_mem_of_mem_piece k 2 0 (hc ∅).1 rfl
  have h1 := congrArg (sndN k 2 0) (congrFun hk {0})
  rw [koszulD_zero, sndN_theta, Pi.zero_apply, map_zero] at h1
  have hν : (nu k 2 0) ((sndN k 2 0) (φ ∅)) ∈ polyPiece k 2 (a + 2 * 0) := by
    have h := nu_mem k 2 0 ht
    rwa [add_sub_cancel_right] at h
  refine ⟨fam ((inlN k 2 0) ((nu k 2 0) ((sndN k 2 0) (φ ∅)))) 0 0 0,
    Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · refine mem_hochschildCochain_two _ (fun I => ?_) (fun h => absurd rfl h)
      (fun _ => fam_zero _ _ _ _) (fun _ => fam_one _ _ _ _) (fun _ => fam_pair _ _ _ _)
    rcases finset_fin_two I with rfl | rfl | rfl | rfl
    · rw [fam_empty]
      exact inlN_mem_piece k 2 0 hν (by norm_num)
    · rw [fam_zero]
      exact zero_mem _
    · rw [fam_one]
      exact zero_mem _
    · rw [fam_pair]
      exact zero_mem _
  · rw [LinearMap.mem_ker]
    refine fam_ext ?_ ?_ ?_ ?_
    · rw [koszulD_empty]
      rfl
    · rw [koszulD_zero, fam_empty, theta_inlN]
      rfl
    · rw [koszulD_one, fam_empty, theta_inlN]
      rfl
    · rw [koszulD_pair, fam_one, fam_zero, map_zero, map_zero, sub_zero]
      rfl
  · have hz : φ - LinearMap.compLeft (negativeHM k 2 0).d (Finset (Fin 2))
        (fam ((inlN k 2 0) ((nu k 2 0) ((sndN k 2 0) (φ ∅)))) 0 0 0) = 0 := by
      rw [sub_eq_zero]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_empty, d_inlN, unitMap_nu_two k h1]
        exact ext_N k 2 0 (by rw [fstN_inrN, hfst]) (by rw [sndN_inrN])
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_zero, map_zero]
        exact (hc {0}).2 (by decide)
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_one, map_zero]
        exact (hc {1}).2 (by decide)
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_pair, map_zero]
        exact (hc {0, 1}).2 (by decide)
    rw [hz]
    exact zero_mem _

/-- The linear functional on the Koszul cochains of the complex of a negative crossing on two
strands: the sum of the coefficients of the image under the multiplication map of the component
in `B(1)` of the value at the given set. -/
def lamN (I : Finset (Fin 2)) : (Finset (Fin 2) → (negativeHM k 2 0).carrier) →ₗ[k] k :=
  eps k ∘ₗ mulMap k 2 0 ∘ₗ sndN k 2 0 ∘ₗ
    LinearMap.proj (R := k) (φ := fun _ : Finset (Fin 2) => (negativeHM k 2 0).carrier) I

/-- The functional `λ_I` evaluated: the sum of the coefficients of the image under the
multiplication map of the `B`-component of the member indexed by `I`. -/
theorem lamN_apply (I : Finset (Fin 2)) (φ : Finset (Fin 2) → (negativeHM k 2 0).carrier) :
    lamN k I φ = eps k ((mulMap k 2 0) ((sndN k 2 0) (φ I))) :=
  rfl

/-- The functionals `λ_I` vanish on the Koszul coboundaries of the complex of the negative
crossing. -/
theorem lamN_koszulD (I : Finset (Fin 2)) (χ : Finset (Fin 2) → (negativeHM k 2 0).carrier) :
    lamN k I ((negativeHM k 2 0).koszulD χ) = 0 := by
  rw [lamN_apply, mulMap_sndN_koszulD, map_zero]

/-- The functionals `λ_I` vanish on the image of the differential of the complex of the
negative crossing. -/
theorem lamN_compLeft_d (I : Finset (Fin 2)) (ψ : Finset (Fin 2) → (negativeHM k 2 0).carrier) :
    lamN k I (LinearMap.compLeft (negativeHM k 2 0).d (Finset (Fin 2)) ψ) = 0 := by
  rw [lamN_apply, LinearMap.compLeft_apply, Function.comp_apply, sndN_d, mulMap_unitMap_two,
    eps_mul_X_sub_X]

/-- In homological degree `1` and Hochschild degree `2` the triply graded homology of the complex
of a negative crossing on two strands is free of rank one in every even internal degree
`2 d - 6 ≥ -6`. -/
theorem HHH_negativeHM_nonempty_linearEquiv_two (d : ℕ) :
    Nonempty (HHH (negativeHM k 2 0) (2 * (d : ℤ) - 6) 2 1 ≃ₗ[k] k) := by
  refine HHH_nonempty_linearEquiv (negativeHM k 2 0) (lamN k {0, 1}) ?_ ?_ ?_
    (fam 0 0 0 ((inrN k 2 0) ((incl k 2 0) (X 1 ^ d)))) ?_ ?_ ?_
  · rintro φ ⟨χ, -, rfl⟩
    exact lamN_koszulD k _ χ
  · intro ψ _
    exact lamN_compLeft_d k _ ψ
  · intro φ hφ hlam
    have hc : φ ∈ (negativeHM k 2 0).hochschildCochain (2 * (d : ℤ) - 6) 2 1 :=
      (Submodule.mem_inf.mp hφ).1
    have hfst : ∀ I, (fstN k 2 0) (φ I) = 0 := fun I =>
      fstN_eq_zero_of_mem_piece k 2 0 (hc I).1 (by norm_num)
    have ht : (sndN k 2 0) (φ {0, 1}) ∈ soergelPiece k 2 0 (2 * (d : ℤ)) := by
      have h := sndN_mem_of_mem_piece k 2 0 (hc {0, 1}).1 rfl
      rwa [show 2 * (d : ℤ) - 6 + 2 * 2 + 2 = 2 * (d : ℤ) by ring] at h
    rw [lamN_apply] at hlam
    obtain ⟨r, hr, m, hm, htrm⟩ := exists_eq_unitMap_add_xi_mul k ht hlam
    refine ⟨fam 0 0 0 ((inlN k 2 0) r), Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
        (fun _ => fam_zero _ _ _ _) (fun _ => fam_one _ _ _ _) (fun h => absurd rfl h)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact zero_mem _
      · rw [fam_zero]
        exact zero_mem _
      · rw [fam_one]
        exact zero_mem _
      · rw [fam_pair]
        refine inlN_mem_piece k 2 0 ?_ (by norm_num)
        rwa [show 2 * (d : ℤ) - 6 + 2 * 2 = 2 * (d : ℤ) - 2 by ring]
    · rw [LinearMap.mem_ker]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        rfl
      · rw [koszulD_zero, fam_empty, map_zero]
        rfl
      · rw [koszulD_one, fam_empty, map_zero]
        rfl
      · rw [koszulD_pair, fam_one, fam_zero, map_zero, map_zero, sub_zero]
        rfl
    · refine Submodule.mem_map.mpr ⟨fam 0 0 ((inrN k 2 0) m) 0, ?_, ?_⟩
      · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
          (fun h => absurd (by norm_num) h) (fun h => absurd (by norm_num) h)
          (fun _ => fam_pair _ _ _ _)
        rcases finset_fin_two I with rfl | rfl | rfl | rfl
        · rw [fam_empty]
          exact zero_mem _
        · rw [fam_zero]
          exact zero_mem _
        · rw [fam_one]
          refine inrN_mem_piece k 2 0 ?_ rfl
          rwa [show 2 * (d : ℤ) - 6 + 2 * (2 - 1) + 2 = 2 * (d : ℤ) - 2 by ring]
        · rw [fam_pair]
          exact zero_mem _
      · refine fam_ext ?_ ?_ ?_ ?_
        · rw [koszulD_empty, Pi.sub_apply, LinearMap.compLeft_apply, Function.comp_apply,
            fam_empty, map_zero, sub_zero]
          exact ((hc ∅).2 (by decide)).symm
        · rw [koszulD_zero, fam_empty, map_zero, Pi.sub_apply, LinearMap.compLeft_apply,
            Function.comp_apply, fam_zero, map_zero, sub_zero]
          exact ((hc {0}).2 (by decide)).symm
        · rw [koszulD_one, fam_empty, map_zero, Pi.sub_apply, LinearMap.compLeft_apply,
            Function.comp_apply, fam_one, map_zero, sub_zero]
          exact ((hc {1}).2 (by decide)).symm
        · rw [koszulD_pair, fam_one, fam_zero, map_zero, sub_zero, theta_inrN, Pi.sub_apply,
            LinearMap.compLeft_apply, Function.comp_apply, fam_pair, d_inlN]
          refine ext_N k 2 0 ?_ ?_
          · rw [fstN_inrN, map_sub, fstN_inrN, sub_zero, hfst]
          · rw [sndN_inrN, map_sub, sndN_inrN, htrm]
            abel
  · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
        (fun _ => fam_zero _ _ _ _) (fun _ => fam_one _ _ _ _) (fun h => absurd rfl h)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact zero_mem _
      · rw [fam_zero]
        exact zero_mem _
      · rw [fam_one]
        exact zero_mem _
      · rw [fam_pair]
        refine inrN_mem_piece k 2 0 (incl_mem k 2 0 ?_) rfl
        rw [show 2 * (d : ℤ) - 6 + 2 * 2 + 2 = 2 * (d : ℤ) by ring]
        exact X_pow_mem_polyPiece k 2 1 d
    · rw [LinearMap.mem_ker]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        rfl
      · rw [koszulD_zero, fam_empty, map_zero]
        rfl
      · rw [koszulD_one, fam_empty, map_zero]
        rfl
      · rw [koszulD_pair, fam_one, fam_zero, map_zero, map_zero, sub_zero]
        rfl
  · have hz : LinearMap.compLeft (negativeHM k 2 0).d (Finset (Fin 2))
        (fam 0 0 0 ((inrN k 2 0) ((incl k 2 0) (X 1 ^ d)))) = 0 := by
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_empty, map_zero]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_zero, map_zero]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_one, map_zero]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_pair, d_inrN]
        rfl
    rw [hz]
    exact zero_mem _
  · rw [lamN_apply, fam_pair, sndN_inrN, mulMap_incl, eps_X_pow]

/-- In homological degree `1` and Hochschild degree `1` the triply graded homology of the complex
of a negative crossing on two strands is free of rank one in every even internal degree
`2 d - 4 ≥ -4`. -/
theorem HHH_negativeHM_nonempty_linearEquiv_one (d : ℕ) :
    Nonempty (HHH (negativeHM k 2 0) (2 * (d : ℤ) - 4) 1 1 ≃ₗ[k] k) := by
  refine HHH_nonempty_linearEquiv (negativeHM k 2 0) (lamN k {0}) ?_ ?_ ?_
    (fam 0 ((inrN k 2 0) ((incl k 2 0) (X 1 ^ d)))
      ((inrN k 2 0) ((incl k 2 0) (-(X 1 ^ d)))) 0) ?_ ?_ ?_
  · rintro φ ⟨χ, -, rfl⟩
    exact lamN_koszulD k _ χ
  · intro ψ _
    exact lamN_compLeft_d k _ ψ
  · intro φ hφ hlam
    have hc : φ ∈ (negativeHM k 2 0).hochschildCochain (2 * (d : ℤ) - 4) 1 1 :=
      (Submodule.mem_inf.mp hφ).1
    have hk : (negativeHM k 2 0).koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
    have hfst : ∀ I, (fstN k 2 0) (φ I) = 0 := fun I =>
      fstN_eq_zero_of_mem_piece k 2 0 (hc I).1 (by norm_num)
    have ht : ∀ I, (sndN k 2 0) (φ I) ∈ soergelPiece k 2 0 (2 * (d : ℤ)) := by
      intro I
      have h := sndN_mem_of_mem_piece k 2 0 (hc I).1 rfl
      rwa [show 2 * (d : ℤ) - 4 + 2 * 1 + 2 = 2 * (d : ℤ) by ring] at h
    rw [lamN_apply] at hlam
    obtain ⟨r, hr, m, hm, htrm⟩ := exists_eq_unitMap_add_xi_mul k (ht {0}) hlam
    have hp := congrArg (sndN k 2 0) (congrFun hk {0, 1})
    rw [koszulD_pair, map_sub, sndN_theta, sndN_theta, Pi.zero_apply, map_zero, xi_one_eq] at hp
    have hs : (xi k 2 0 0) * ((sndN k 2 0) (φ {0}) + (sndN k 2 0) (φ {1})) = 0 := by
      linear_combination (exp := 1) hp
    have hsu := unitMap_nu_two k hs
    have hνs : (nu k 2 0) ((sndN k 2 0) (φ {0}) + (sndN k 2 0) (φ {1})) ∈
        polyPiece k 2 (2 * (d : ℤ) - 2) :=
      nu_mem k 2 0 (add_mem (ht {0}) (ht {1}))
    refine ⟨fam 0 ((inlN k 2 0) r)
        ((inlN k 2 0) ((nu k 2 0) ((sndN k 2 0) (φ {0}) + (sndN k 2 0) (φ {1})) - r)) 0,
      Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => fam_pair _ _ _ _)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact zero_mem _
      · rw [fam_zero]
        refine inlN_mem_piece k 2 0 ?_ (by norm_num)
        rwa [show 2 * (d : ℤ) - 4 + 2 * 1 = 2 * (d : ℤ) - 2 by ring]
      · rw [fam_one]
        refine inlN_mem_piece k 2 0 ?_ (by norm_num)
        rw [show 2 * (d : ℤ) - 4 + 2 * 1 = 2 * (d : ℤ) - 2 by ring]
        exact sub_mem hνs hr
      · rw [fam_pair]
        exact zero_mem _
    · rw [LinearMap.mem_ker]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        rfl
      · rw [koszulD_zero, fam_empty, map_zero]
        rfl
      · rw [koszulD_one, fam_empty, map_zero]
        rfl
      · rw [koszulD_pair, fam_one, fam_zero, theta_inlN, theta_inlN, sub_zero]
        rfl
    · refine Submodule.mem_map.mpr ⟨fam ((inrN k 2 0) m) 0 0 0, ?_, ?_⟩
      · refine mem_hochschildCochain_two _ (fun I => ?_) (fun h => absurd (by norm_num) h)
          (fun _ => fam_zero _ _ _ _) (fun _ => fam_one _ _ _ _) (fun _ => fam_pair _ _ _ _)
        rcases finset_fin_two I with rfl | rfl | rfl | rfl
        · rw [fam_empty]
          refine inrN_mem_piece k 2 0 ?_ rfl
          rwa [show 2 * (d : ℤ) - 4 + 2 * (1 - 1) + 2 = 2 * (d : ℤ) - 2 by ring]
        · rw [fam_zero]
          exact zero_mem _
        · rw [fam_one]
          exact zero_mem _
        · rw [fam_pair]
          exact zero_mem _
      · refine fam_ext ?_ ?_ ?_ ?_
        · rw [koszulD_empty, Pi.sub_apply, LinearMap.compLeft_apply, Function.comp_apply,
            fam_empty, map_zero, sub_zero]
          exact ((hc ∅).2 (by decide)).symm
        · rw [koszulD_zero, fam_empty, theta_inrN, Pi.sub_apply, LinearMap.compLeft_apply,
            Function.comp_apply, fam_zero, d_inlN]
          refine ext_N k 2 0 ?_ ?_
          · rw [fstN_inrN, map_sub, fstN_inrN, sub_zero, hfst]
          · rw [sndN_inrN, map_sub, sndN_inrN, htrm]
            abel
        · rw [koszulD_one, fam_empty, theta_inrN, Pi.sub_apply, LinearMap.compLeft_apply,
            Function.comp_apply, fam_one, d_inlN]
          refine ext_N k 2 0 ?_ ?_
          · rw [fstN_inrN, map_sub, fstN_inrN, sub_zero, hfst]
          · rw [sndN_inrN, map_sub, sndN_inrN, map_sub, hsu, xi_one_eq]
            linear_combination (exp := 1) htrm
        · rw [koszulD_pair, fam_one, fam_zero, map_zero, map_zero, sub_zero, Pi.sub_apply,
            LinearMap.compLeft_apply, Function.comp_apply, fam_pair, map_zero, sub_zero]
          exact ((hc {0, 1}).2 (by decide)).symm
  · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · refine mem_hochschildCochain_two _ (fun I => ?_) (fun _ => fam_empty _ _ _ _)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => fam_pair _ _ _ _)
      rcases finset_fin_two I with rfl | rfl | rfl | rfl
      · rw [fam_empty]
        exact zero_mem _
      · rw [fam_zero]
        refine inrN_mem_piece k 2 0 (incl_mem k 2 0 ?_) rfl
        rw [show 2 * (d : ℤ) - 4 + 2 * 1 + 2 = 2 * (d : ℤ) by ring]
        exact X_pow_mem_polyPiece k 2 1 d
      · rw [fam_one]
        refine inrN_mem_piece k 2 0 (incl_mem k 2 0 ?_) rfl
        rw [show 2 * (d : ℤ) - 4 + 2 * 1 + 2 = 2 * (d : ℤ) by ring]
        exact neg_mem (X_pow_mem_polyPiece k 2 1 d)
      · rw [fam_pair]
        exact zero_mem _
    · rw [LinearMap.mem_ker]
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [koszulD_empty]
        rfl
      · rw [koszulD_zero, fam_empty, map_zero]
        rfl
      · rw [koszulD_one, fam_empty, map_zero]
        rfl
      · rw [koszulD_pair, fam_one, fam_zero, theta_inrN, theta_inrN]
        refine ext_N k 2 0 ?_ ?_
        · rw [map_sub, fstN_inrN, fstN_inrN, sub_zero]
          rfl
        · rw [map_sub, sndN_inrN, sndN_inrN, xi_one_eq, map_neg, Pi.zero_apply, map_zero]
          ring
  · have hz : LinearMap.compLeft (negativeHM k 2 0).d (Finset (Fin 2))
        (fam 0 ((inrN k 2 0) ((incl k 2 0) (X 1 ^ d)))
          ((inrN k 2 0) ((incl k 2 0) (-(X 1 ^ d)))) 0) = 0 := by
      refine fam_ext ?_ ?_ ?_ ?_
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_empty, map_zero]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_zero, d_inrN]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_one, d_inrN]
        rfl
      · rw [LinearMap.compLeft_apply, Function.comp_apply, fam_pair, map_zero]
        rfl
    rw [hz]
    exact zero_mem _
  · rw [lamN_apply, fam_zero, sndN_inrN, mulMap_incl, eps_X_pow]

/-- The triply graded homology of the complex of a negative crossing on two strands, in the
normalisation of Hogancamp and Mellit, vanishes outside homological degree `1`, Hochschild
degrees `1` and `2` and the internal degrees `a` with `a + 2 j + 2` even and nonnegative. -/
theorem HHH_negativeHM_subsingleton {a j b : ℤ}
    (h : ¬(b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a)) :
    Subsingleton (HHH (negativeHM k 2 0) a j b) := by
  by_cases hb0 : b = 0
  · subst hb0
    exact HHH_negativeHM_subsingleton_zero k 2 0 a j
  by_cases hb1 : b = 1
  · subst hb1
    by_cases hj0 : j = 0
    · subst hj0
      exact HHH_negativeHM_subsingleton_one_zero k a
    by_cases hj : j = 1 ∨ j = 2
    · refine HHH_subsingleton_of_piece _ (negativeHM_piece_eq_bot_of_soergelPiece k 2 0 ?_)
      by_cases ha : 0 ≤ a + 2 * j + 2
      · have hodd : Odd (a + 2 * j + 2) := by
          have hne : ¬Even a := fun hev => h ⟨rfl, hj, ha, hev⟩
          rw [Int.not_even_iff_odd] at hne
          have h2 := hne.add_even (even_two_mul (j + 1))
          rwa [show a + 2 * (j + 1) = a + 2 * j + 2 by ring] at h2
        exact soergelPiece_eq_bot_of_odd k 2 0 hodd
      · exact soergelPiece_eq_bot_of_neg k 2 0 (not_le.mp ha)
    · refine HHH_subsingleton_of_cochain _ ?_
      by_cases hneg : j < 0
      · exact hochschildCochain_eq_bot_of_neg _ a hneg 1
      · exact hochschildCochain_eq_bot_of_gt _ a (by push_cast; omega) 1
  · exact HHH_subsingleton_of_piece _ (negativeHM_piece_eq_bot k 2 0 hb0 hb1)

/-- The triply graded homology of the complex of a negative crossing on two strands, in the
normalisation of Hogancamp and Mellit, is free of rank one in homological degree `1`, Hochschild
degree `1` or `2` and every internal degree `a` with `a + 2 j + 2` even and nonnegative. -/
theorem HHH_negativeHM_nonempty_linearEquiv {a j : ℤ} (hj : j = 1 ∨ j = 2)
    (ha : 0 ≤ a + 2 * j + 2) (hev : Even a) :
    Nonempty (HHH (negativeHM k 2 0) a j 1 ≃ₗ[k] k) := by
  obtain ⟨c, hc⟩ := hev
  rcases hj with rfl | rfl
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c + 2 by omega)
    have h2 : a = 2 * (d : ℤ) - 4 := by omega
    subst h2
    exact HHH_negativeHM_nonempty_linearEquiv_one k d
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c + 3 by omega)
    have h2 : a = 2 * (d : ℤ) - 6 := by omega
    subst h2
    exact HHH_negativeHM_nonempty_linearEquiv_two k d

/-- **The triply graded homology of one negative crossing on two strands**, in the normalisation
of Hogancamp and Mellit: it is free of rank one in the tridegrees `Q^a A^j T^1` with `j = 1, 2`
and `a + 2 j + 2` even and nonnegative, and zero elsewhere. In the variables `q = Q²`,
`a = A Q⁻²` this is the series `Q⁻⁴ A T (1 + a) / (1 - q)`: that of the unknot, shifted. -/
theorem finrank_HHH_negativeHM [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (negativeHM k 2 0) a j b) =
      if b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, hj, ha, hev⟩ := h
    obtain ⟨e⟩ := HHH_negativeHM_nonempty_linearEquiv k hj ha hev
    rw [e.finrank_eq, Module.finrank_self]
  · have := HHH_negativeHM_subsingleton k h
    exact Module.finrank_zero_of_subsingleton

/-- The triply graded homology of the complex of the negative crossing on two strands is free
in every tridegree. -/
theorem free_HHH_negativeHM (a j b : ℤ) : Module.Free k (HHH (negativeHM k 2 0) a j b) := by
  by_cases h : b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a
  · obtain ⟨rfl, hj, ha, hev⟩ := h
    obtain ⟨e⟩ := HHH_negativeHM_nonempty_linearEquiv k hj ha hev
    exact Module.Free.of_equiv e.symm
  · have := HHH_negativeHM_subsingleton k h
    infer_instance

/-- The triply graded homology of the complex of the negative crossing on two strands is
finitely generated in every tridegree. -/
theorem finite_HHH_negativeHM (a j b : ℤ) : Module.Finite k (HHH (negativeHM k 2 0) a j b) := by
  by_cases h : b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a
  · obtain ⟨rfl, hj, ha, hev⟩ := h
    obtain ⟨e⟩ := HHH_negativeHM_nonempty_linearEquiv k hj ha hev
    exact Module.Finite.equiv e.symm
  · have := HHH_negativeHM_subsingleton k h
    infer_instance

/-- **The two Markov moves on two strands.** The triply graded homology of a negative crossing
is that of a positive crossing shifted by `Q⁻⁴ A T`. -/
theorem finrank_HHH_negativeHM_eq [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (negativeHM k 2 0) a j b) =
      Module.finrank k (HHH (positiveHM k 2 0) (a + 4) (j - 1) (b - 1)) := by
  rw [finrank_HHH_negativeHM, finrank_HHH_positiveHM]
  have hiff : (b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a) ↔
      (b - 1 = 0 ∧ (j - 1 = 0 ∨ j - 1 = 1) ∧ 0 ≤ a + 4 + 2 * (j - 1) ∧ Even (a + 4)) := by
    constructor
    · rintro ⟨hb, hj, ha, hev⟩
      exact ⟨by omega, by omega, by omega, hev.add (by decide)⟩
    · rintro ⟨hb, hj, ha, hev⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      have h4 := hev.sub (show Even (4 : ℤ) by decide)
      rwa [add_sub_cancel_right] at h4
  simp only [hiff]

/-- The Rouquier complex of the word `σ_1⁻¹` on two strands is homotopy equivalent to the complex
of a negative crossing. -/
theorem rouquierHM_inverse_crossing_homotopyEquivalent :
    (rouquierHM k 2 [(0, false)]).HomotopyEquivalent (negativeHM k 2 0) :=
  (BimoduleComplex.HtpyEquiv.rightUnit (negativeHM k 2 0)).homotopyEquivalent

/-- **The triply graded homology of the braid `σ_1⁻¹` on two strands**, in the normalisation of
Hogancamp and Mellit, is that of the unknot shifted by `Q⁻⁴ A T`: free of rank one in the
tridegrees `Q^a A^j T^1` with `j = 1, 2` and `a + 2 j + 2` even and nonnegative, and zero
elsewhere. -/
theorem finrank_HHH_rouquierHM_inverse_crossing [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, false)]) a j b) =
      if b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0 := by
  rw [(rouquierHM_inverse_crossing_homotopyEquivalent k).finrank_HHH_eq a j b,
    finrank_HHH_negativeHM]

/-- The triply graded homology of the braid `σ_1⁻¹` on two strands is that of the braid `σ_1`
shifted by `Q⁻⁴ A T`. -/
theorem finrank_HHH_rouquierHM_inverse_crossing_eq [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, false)]) a j b) =
      Module.finrank k (HHH (rouquierHM k 2 [(0, true)]) (a + 4) (j - 1) (b - 1)) := by
  rw [(rouquierHM_inverse_crossing_homotopyEquivalent k).finrank_HHH_eq a j b,
    (rouquierHM_crossing_homotopyEquivalent k).finrank_HHH_eq, finrank_HHH_negativeHM_eq]

/-- The triply graded homology of the Rouquier complex of `σ_1⁻¹` on two strands is finitely
generated in every tridegree. -/
theorem finite_HHH_rouquierHM_inverse_crossing (a j b : ℤ) :
    Module.Finite k (HHH (rouquierHM k 2 [(0, false)]) a j b) := by
  obtain ⟨e⟩ :=
    (rouquierHM_inverse_crossing_homotopyEquivalent k).nonempty_linearEquiv_HHH a j b
  have := finite_HHH_negativeHM k a j b
  exact Module.Finite.equiv e.symm

end NegTwo

section GradedEquiv

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
  (e : M.carrier ≃ₗ[k] N.carrier)

/-- A linear equivalence of the underlying modules, applied to families indexed by the sets of
variables. -/
def famEquiv : (Finset (Fin n) → M.carrier) ≃ₗ[k] (Finset (Fin n) → N.carrier) :=
  LinearEquiv.piCongrRight fun _ => e

/-- The equivalence of families acts on each member of a family. -/
theorem famEquiv_apply (φ : Finset (Fin n) → M.carrier) (I : Finset (Fin n)) :
    famEquiv e φ I = e (φ I) :=
  rfl

/-- The inverse of the equivalence of families acts on each member of a family. -/
theorem famEquiv_symm_apply (ψ : Finset (Fin n) → N.carrier) (I : Finset (Fin n)) :
    (famEquiv e).symm ψ I = e.symm (ψ I) :=
  rfl

variable (hxl : ∀ i m, e (M.xl i m) = N.xl i (e m)) (hxr : ∀ i m, e (M.xr i m) = N.xr i (e m))

include hxl hxr in
/-- An equivalence that commutes with the two actions of the variables commutes with the Koszul
differentials. -/
theorem koszulD_famEquiv (φ : Finset (Fin n) → M.carrier) :
    N.koszulD (famEquiv e φ) = famEquiv e (M.koszulD φ) := by
  funext I
  rw [famEquiv_apply, koszulD_apply, koszulD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, famEquiv_apply, theta_apply, theta_apply, map_sub, hxl, hxr]

variable {a b : ℤ} (hpiece : ∀ p q m, m ∈ M.piece p q ↔ e m ∈ N.piece (p + a) (q + b))

include hpiece in
/-- An equivalence of bidegree `(a, b)` carries the Koszul cochains of tridegree `(p, j, q)` onto
those of tridegree `(p + a, j, q + b)`. -/
theorem map_famEquiv_hochschildCochain {p p' q q' : ℤ} (hp : p + a = p') (hq : q + b = q')
    (j : ℤ) :
    (M.hochschildCochain p j q).map (famEquiv e).toLinearMap = N.hochschildCochain p' j q' := by
  subst hp hq
  ext ψ
  constructor
  · rintro ⟨φ, hφ, rfl⟩ I
    refine ⟨?_, fun hI => ?_⟩
    · have h := (hpiece _ _ _).1 (hφ I).1
      rwa [show p + 2 * j + a = p + a + 2 * j by ring] at h
    · rw [LinearEquiv.coe_coe, famEquiv_apply, (hφ I).2 hI, map_zero]
  · intro hψ
    refine ⟨(famEquiv e).symm ψ, fun I => ⟨?_, fun hI => ?_⟩, LinearEquiv.apply_symm_apply _ _⟩
    · rw [hpiece, famEquiv_symm_apply, LinearEquiv.apply_symm_apply,
        show p + 2 * j + a = p + a + 2 * j by ring]
      exact (hψ I).1
    · rw [famEquiv_symm_apply, (hψ I).2 hI, map_zero]

include hxl hxr hpiece in
/-- An equivalence of bidegree `(a, b)` that commutes with the actions carries the Koszul
cocycles of tridegree `(p, j, q)` onto those of tridegree `(p + a, j, q + b)`. -/
theorem map_famEquiv_hochschildCocycle {p p' q q' : ℤ} (hp : p + a = p') (hq : q + b = q')
    (j : ℤ) :
    (M.hochschildCocycle p j q).map (famEquiv e).toLinearMap = N.hochschildCocycle p' j q' := by
  rw [hochschildCocycle, hochschildCocycle,
    Submodule.map_inf _ (famEquiv e).injective,
    map_famEquiv_hochschildCochain e hpiece hp hq j,
    map_ker_of_comm (famEquiv e) (famEquiv e) M.koszulD N.koszulD (koszulD_famEquiv e hxl hxr)]

include hxl hxr hpiece in
/-- An equivalence of bidegree `(a, b)` that commutes with the actions carries the Koszul
coboundaries of tridegree `(p, j, q)` onto those of tridegree `(p + a, j, q + b)`. -/
theorem map_famEquiv_hochschildCoboundary {p p' q q' : ℤ} (hp : p + a = p') (hq : q + b = q')
    (j : ℤ) :
    (M.hochschildCoboundary p j q).map (famEquiv e).toLinearMap =
      N.hochschildCoboundary p' j q' := by
  rw [hochschildCoboundary, hochschildCoboundary,
    ← map_famEquiv_hochschildCochain e hpiece hp hq (j - 1), ← Submodule.map_comp,
    ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  exact (koszulD_famEquiv e hxl hxr φ).symm

/-- An equivalence of bidegree `(a, b)` that commutes with the actions induces an equivalence of
Hochschild cohomology, from tridegree `(p, j, q)` to tridegree `(p + a, j, q + b)`. -/
noncomputable def hochschildCohomologyEquiv {p p' q q' : ℤ} (hp : p + a = p') (hq : q + b = q')
    (j : ℤ) : M.hochschildCohomology p j q ≃ₗ[k] N.hochschildCohomology p' j q' :=
  subquotientEquiv (famEquiv e) _ _ _ _ (map_famEquiv_hochschildCocycle e hxl hxr hpiece hp hq j)
    (map_famEquiv_hochschildCoboundary e hxl hxr hpiece hp hq j)

/-- The induced equivalence of Hochschild cohomology sends the class of a cocycle to the class
of its image. -/
theorem hochschildCohomologyEquiv_hochschildClass {p p' q q' : ℤ} (hp : p + a = p')
    (hq : q + b = q') (j : ℤ) (φ : M.hochschildCocycle p j q) :
    hochschildCohomologyEquiv e hxl hxr hpiece hp hq j (M.hochschildClass p j q φ) =
      N.hochschildClass p' j q' ⟨famEquiv e φ.1,
        map_famEquiv_hochschildCocycle e hxl hxr hpiece hp hq j ▸
          Submodule.mem_map_of_mem φ.2⟩ :=
  rfl

variable (u : kˣ) (hd : ∀ m, e (M.d m) = (u : k) • N.d (e m))

include hd in
/-- If the equivalence commutes with the differentials up to the unit `u`, the induced
equivalences of Hochschild cohomology commute with the maps induced by the differentials up to
the same unit. -/
theorem hochschildMap_hochschildCohomologyEquiv {p p' q q' q₁ q₁' : ℤ} (hp : p + a = p')
    (hq : q + b = q') (hq₁ : q₁ + b = q₁') (h : q + 1 = q₁) (h' : q' + 1 = q₁') (j : ℤ)
    (x : M.hochschildCohomology p j q) :
    hochschildCohomologyEquiv e hxl hxr hpiece hp hq₁ j (M.hochschildMap p j q q₁ h x) =
      (u : k) •
        N.hochschildMap p' j q' q₁' h' (hochschildCohomologyEquiv e hxl hxr hpiece hp hq j x) := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective p j q x
  rw [hochschildMap_hochschildClass, hochschildCohomologyEquiv_hochschildClass,
    hochschildCohomologyEquiv_hochschildClass, hochschildMap_hochschildClass, ← map_smul]
  congr 1
  refine Subtype.ext (funext fun I => ?_)
  change e (M.d (φ.1 I)) = (u : k) • N.d (e (φ.1 I))
  exact hd _

include hxl hxr hpiece hd in
/-- An equivalence of the underlying modules of two complexes that commutes with the two actions
of the variables, has bidegree `(a, b)` and commutes with the differentials up to a unit
identifies the triply graded homology of the first complex in tridegree `(p, j, q)` with that
of the second in tridegree `(p + a, j, q + b)`. -/
theorem HHH_nonempty_linearEquiv_of_equiv (p j q : ℤ) :
    Nonempty (HHH M p j q ≃ₗ[k] HHH N (p + a) j (q + b)) := by
  have hq₁ : q + 1 + b = q + b + 1 := by ring
  have hq₀ : q - 1 + b = q + b - 1 := by ring
  have hu : ((u⁻¹ : kˣ) : k) * (u : k) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨subquotientEquiv (hochschildCohomologyEquiv e hxl hxr hpiece rfl rfl j) _ _ _ _ ?_ ?_⟩
  · refine map_ker_of_comm _
      ((hochschildCohomologyEquiv e hxl hxr hpiece rfl hq₁ j).trans
        (LinearEquiv.smulOfUnit u⁻¹)) _ _ fun x => ?_
    rw [LinearEquiv.trans_apply,
      hochschildMap_hochschildCohomologyEquiv e hxl hxr hpiece u hd rfl rfl hq₁ rfl rfl j x]
    have key : ∀ y : N.hochschildCohomology (p + a) j (q + b + 1),
        LinearEquiv.smulOfUnit u⁻¹ ((u : k) • y) = y := fun y => by
      change ((u⁻¹ : kˣ) : k) • ((u : k) • y) = y
      rw [smul_smul, hu, one_smul]
    rw [key]
  · refine map_range_of_comm
      ((hochschildCohomologyEquiv e hxl hxr hpiece rfl hq₀ j).trans
        (LinearEquiv.smulOfUnit u)) _ _ _ fun x => ?_
    rw [LinearEquiv.trans_apply,
      hochschildMap_hochschildCohomologyEquiv e hxl hxr hpiece u hd rfl hq₀ rfl
        (sub_add_cancel q 1) (sub_add_cancel (q + b) 1) j x]
    have key : ∀ y : N.hochschildCohomology (p + a) j (q + b - 1),
        LinearEquiv.smulOfUnit u y = (u : k) • y := fun y => rfl
    rw [key, map_smul]

end GradedEquiv

section Shift

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The triply graded homology of the shifted complex `Q^a T^b M` in tridegree `(p, j, q)` is
that of `M` in tridegree `(p - a, j, q - b)`. -/
theorem HHH_shift_nonempty_linearEquiv (M : BimoduleComplex k n) (a b p j q : ℤ) :
    Nonempty (HHH (M.shift a b) p j q ≃ₗ[k] HHH M (p - a) j (q - b)) := by
  have h := HHH_nonempty_linearEquiv_of_equiv (unshift M a b) (fun _ _ => rfl) (fun _ _ => rfl)
    (a := -a) (b := -b)
    (fun p q m => by
      rw [← sub_eq_add_neg, ← sub_eq_add_neg]
      exact mem_shift_piece_iff M a b)
    (Units.map (Int.castRingHom k : ℤ →* k) b.negOnePow) (fun m => unshift_d M a b m) p j q
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- The triply graded homology of a shifted complex has the ranks of that of the complex, in
the shifted tridegrees. -/
theorem finrank_HHH_shift (M : BimoduleComplex k n) (a b p j q : ℤ) :
    Module.finrank k (HHH (M.shift a b) p j q) = Module.finrank k (HHH M (p - a) j (q - b)) := by
  obtain ⟨e⟩ := HHH_shift_nonempty_linearEquiv M a b p j q
  exact e.finrank_eq

/-- The two normalisations of the Rouquier complex of a braid word give the same triply graded
homology up to a shift: the homology in the normalisation of Elias and Hogancamp in tridegree
`(p, j, q)` is the homology in the normalisation of Hogancamp and Mellit in tridegree
`(p + e, j, q - e)`, where `e` is the number of letters of the word that are generators minus
the number of letters that are inverses of generators. -/
theorem HHH_rouquierEH_nonempty_linearEquiv (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (p j q : ℤ) :
    Nonempty (HHH (rouquierEH k n w) p j q ≃ₗ[k]
      HHH (rouquierHM k n w) (p + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum) j
        (q - (w.map fun x => if x.2 then (1 : ℤ) else -1).sum)) := by
  obtain ⟨e₁⟩ :=
    (rouquierHM_htpyEquiv_shift_rouquierEH k n w).homotopyEquivalent.nonempty_linearEquiv_HHH
      (p + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum) j
      (q - (w.map fun x => if x.2 then (1 : ℤ) else -1).sum)
  obtain ⟨e₂⟩ := HHH_shift_nonempty_linearEquiv (rouquierEH k n w)
    (w.map fun x => if x.2 then (1 : ℤ) else -1).sum
    (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum)
    (p + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum) j
    (q - (w.map fun x => if x.2 then (1 : ℤ) else -1).sum)
  rw [add_sub_cancel_right, sub_neg_eq_add, sub_add_cancel] at e₂
  exact ⟨(e₁.trans e₂).symm⟩

/-- The ranks of the triply graded homology of the Rouquier complex of a braid word in the two
normalisations agree up to the shift by the exponent sum of the word. -/
theorem finrank_HHH_rouquierEH_eq (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (p j q : ℤ) :
    Module.finrank k (HHH (rouquierEH k n w) p j q) =
      Module.finrank k
        (HHH (rouquierHM k n w) (p + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum) j
          (q - (w.map fun x => if x.2 then (1 : ℤ) else -1).sum)) := by
  obtain ⟨e⟩ := HHH_rouquierEH_nonempty_linearEquiv k n w p j q
  exact e.finrank_eq

/-- In the normalisation of Elias and Hogancamp, the triply graded homology of the Rouquier
complex of the crossing on two strands is that of the unknot shifted by `Q⁻¹ T`: it has rank one
in homological degree one, Hochschild degrees zero and one and the odd internal degrees
`2 d - 1 - 2 j`, and vanishes in all other tridegrees. -/
theorem finrank_HHH_rouquierEH_crossing (k : Type) [CommRing k] [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 2 [(0, true)]) a j b) =
      if b = 1 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 1 + 2 * j ∧ Odd a then 1 else 0 := by
  rw [finrank_HHH_rouquierEH_eq, finrank_HHH_rouquierHM_crossing]
  have h : ([((0 : Fin (2 - 1)), true)].map fun x => if x.2 then (1 : ℤ) else -1).sum = 1 := rfl
  rw [h]
  refine if_congr ?_ rfl rfl
  rw [sub_eq_zero, Int.even_add_one, Int.not_even_iff_odd]

/-- In the normalisation of Elias and Hogancamp, the triply graded homology of the Rouquier
complex of the negative crossing on two strands is that of the unknot shifted by `Q⁻³ A`: it has
rank one in homological degree zero, Hochschild degrees one and two and the odd internal degrees
`2 d - 1 - 2 j`, and vanishes in all other tridegrees. -/
theorem finrank_HHH_rouquierEH_inverse_crossing (k : Type) [CommRing k] [Nontrivial k]
    (a j b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 2 [(0, false)]) a j b) =
      if b = 0 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 1 + 2 * j ∧ Odd a then 1 else 0 := by
  rw [finrank_HHH_rouquierEH_eq, finrank_HHH_rouquierHM_inverse_crossing]
  have h : ([((0 : Fin (2 - 1)), false)].map fun x => if x.2 then (1 : ℤ) else -1).sum = -1 :=
    rfl
  rw [h]
  refine if_congr ?_ rfl rfl
  rw [sub_neg_eq_add, add_eq_right, ← sub_eq_add_neg, Int.even_sub_one, Int.not_even_iff_odd,
    show a - 1 + 2 * j + 2 = a + 1 + 2 * j by ring]

end Shift

end Crossing

end Soergel
