import Canon.Lemmas.Soergel.PolynomialAction
import Canon.Soergel.MellitHomology
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# The complex that evaluates Mellit's Hochschild cohomology

Let `R = k[x_1, …, x_n]`, let `R^S` be the symmetric polynomials and let `V = ⊕ k e_i / ∑ e_i`.
Mellit evaluates the Hochschild cohomology of a bimodule `M` over `R ⊗_{R^S} R` with the complex
with terms `Λ^p V ⊗ R ⊗_{R^S} R` in which `e_i` goes to `x_i - x'_i`: it is the cohomology of the
bimodule maps from this complex to `M`.

A bimodule map out of `R ⊗_{R^S} R` is an element on which every symmetric polynomial acts
alike from the left and from the right, so a bimodule map out of `Λ^p V ⊗ R ⊗_{R^S} R` is an
alternating `p`-linear map from `V` with values in these elements. On them `∑ x_i` acts alike
from both sides, which is what lets `V` act.

## Main definitions

* `Soergel.BimoduleComplex.balancedPart M`: the elements on which the symmetric polynomials act
  alike from both sides.
* `Soergel.BimoduleComplex.mellitHochschildCohomology M a j b`: the cohomology of the bimodule
  maps from the complex on `V` to the term of `M` in homological degree `b`.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

variable (M : BimoduleComplex k n)

/-- The elements of `M` on which every symmetric polynomial acts in the same way from the left
and from the right: the largest part of `M` that is a module over `R ⊗_{R^S} R`. It is all of `M`
if the terms of `M` are modules over that ring. -/
def balancedPart : Submodule k M.carrier where
  carrier := {m | ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f m = ract M f m}
  add_mem' := fun hm hm' f hf => by rw [map_add, map_add, hm f hf, hm' f hf]
  zero_mem' := fun f _ => by rw [map_zero, map_zero]
  smul_mem' := fun c m hm f hf => by rw [map_smul, map_smul, hm f hf]

/-- A linear endomorphism that commutes with the variables on both sides preserves the balanced
part. -/
theorem map_mem_balancedPart (g : M.carrier →ₗ[k] M.carrier)
    (hl : ∀ i m, g (M.xl i m) = M.xl i (g m)) (hr : ∀ i m, g (M.xr i m) = M.xr i (g m))
    {m : M.carrier} (hm : m ∈ M.balancedPart) : g m ∈ M.balancedPart := fun f hf => by
  rw [← comp_lact M M g hl, ← comp_ract M M g hr, hm f hf]

/-- The operator `m ↦ x_i m - m x_i` preserves the balanced part. -/
theorem theta_mem_balancedPart (i : Fin n) {m : M.carrier} (hm : m ∈ M.balancedPart) :
    M.theta i m ∈ M.balancedPart := by
  rw [theta, LinearMap.sub_apply]
  exact sub_mem
    (M.map_mem_balancedPart (M.xl i) (fun j => M.xl_comm_apply i j)
      (fun j => M.xl_xr_comm_apply i j) hm)
    (M.map_mem_balancedPart (M.xr i) (fun j m => (M.xl_xr_comm_apply j i m).symm)
      (fun j => M.xr_comm_apply i j) hm)

/-- On the balanced part the operators `m ↦ x_i m - m x_i` add up to zero. -/
theorem sum_theta_of_mem_balancedPart {m : M.carrier} (hm : m ∈ M.balancedPart) :
    ∑ i, M.theta i m = 0 := by
  have h := hm (∑ i, MvPolynomial.X i) fun e => by
    rw [map_sum]
    simp only [MvPolynomial.rename_X]
    exact Equiv.sum_comp e fun i => (MvPolynomial.X i : MvPolynomial (Fin n) k)
  simp only [map_sum, LinearMap.sum_apply, lact, ract, polyAct_X] at h
  simp only [theta, LinearMap.sub_apply, Finset.sum_sub_distrib, h, sub_self]

/-- The action of `V` on the balanced part: the class of `e_i` acts by `m ↦ x_i m - m x_i`, for
every `i`, so the class of `c` by `∑ c_i (x_i m - m x_i)`. -/
def mellitTheta : mellitSpace k n →ₗ[k] Module.End k M.balancedPart :=
  Submodule.liftQ _
    (∑ i, (LinearMap.proj i : (Fin n → k) →ₗ[k] k).smulRight
      ((M.theta i).restrict fun _ => M.theta_mem_balancedPart i))
    (by
      rw [Submodule.span_le]
      rintro c rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine LinearMap.ext fun m => Subtype.ext ?_
      simpa [LinearMap.sum_apply] using M.sum_theta_of_mem_balancedPart m.2)

/-- The action of the class of a tuple, as an element of `M`. -/
theorem coe_mellitTheta_mk (c : Fin n → k) (m : M.balancedPart) :
    (M.mellitTheta (Submodule.Quotient.mk c) m : M.carrier) = ∑ i, c i • M.theta i m := by
  change (((∑ i, (LinearMap.proj i : (Fin n → k) →ₗ[k] k).smulRight
    ((M.theta i).restrict fun _ => M.theta_mem_balancedPart i)) c) m : M.carrier) = _
  simp [LinearMap.sum_apply]

/-- The bimodule maps from the terms `Λ^p V ⊗ R ⊗_{R^S} R` to `M`, for all `p`: the alternating
`p`-linear maps from `V` to the balanced part. -/
abbrev MellitCochains : Type :=
  (p : ℕ) → (mellitSpace k n [⋀^Fin p]→ₗ[k] M.balancedPart)

/-- The cochains form an additive group, degree by degree. -/
instance (priority := high) : AddCommGroup M.MellitCochains := Pi.addCommGroup

/-- The formula of the differential defines an alternating map: it is the one that is built from
the linear map sending `v` in `V` to `φ` followed by the action of `v`. -/
theorem exists_alternatingMap_mellitTheta (p : ℕ)
    (φ : mellitSpace k n [⋀^Fin p]→ₗ[k] M.balancedPart) :
    ∃ ψ : mellitSpace k n [⋀^Fin (p + 1)]→ₗ[k] M.balancedPart,
      ∀ v : Fin (p + 1) → mellitSpace k n,
        ψ v = ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • M.mellitTheta (v i) (φ (i.removeNth v)) :=
  ⟨AlternatingMap.alternatizeUncurryFin
    { toFun := fun v => (M.mellitTheta v).compAlternatingMap φ
      map_add' := fun v w => by ext u; simp
      map_smul' := fun c v => by ext u; simp },
    fun v => AlternatingMap.alternatizeUncurryFin_apply _ v⟩

/-- The differential of an alternating `p`-linear map `φ` from `V`: the alternating
`(p + 1)`-linear map `(v_0, …, v_p) ↦ ∑ (-1) ^ i v_i · φ(v_0, …, v_{i-1}, v_{i+1}, …, v_p)`. -/
def mellitDStep (p : ℕ) (φ : mellitSpace k n [⋀^Fin p]→ₗ[k] M.balancedPart) :
    mellitSpace k n [⋀^Fin (p + 1)]→ₗ[k] M.balancedPart where
  toFun v := ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • M.mellitTheta (v i) (φ (i.removeNth v))
  map_update_add' v i x y := by
    obtain ⟨ψ, hψ⟩ := M.exists_alternatingMap_mellitTheta p φ
    simp only [← hψ]
    exact ψ.map_update_add v i x y
  map_update_smul' v i c x := by
    obtain ⟨ψ, hψ⟩ := M.exists_alternatingMap_mellitTheta p φ
    simp only [← hψ]
    exact ψ.map_update_smul v i c x
  map_eq_zero_of_eq' v i j h hij := by
    obtain ⟨ψ, hψ⟩ := M.exists_alternatingMap_mellitTheta p φ
    simp only [← hψ]
    exact ψ.map_eq_zero_of_eq v h hij

/-- The differential of the cochains: composition with the differential of the complex on `V`,
which is induced by `e_i ↦ x_i - x'_i`. -/
def mellitD : M.MellitCochains →ₗ[k] M.MellitCochains where
  toFun φ p := match p with
    | 0 => 0
    | p + 1 => M.mellitDStep p (φ p)
  map_add' φ ψ := by
    funext p
    cases p with
    | zero => simp
    | succ p =>
      refine AlternatingMap.ext fun v => ?_
      simp [mellitDStep, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext p
    cases p with
    | zero => simp
    | succ p =>
      refine AlternatingMap.ext fun v => ?_
      simp [mellitDStep, Finset.smul_sum, smul_comm c]

/-- The cochains of Hochschild degree `j`, internal degree `a` and homological degree `b`: the
alternating `j`-linear maps from `V` with values of internal degree `a + 2 j` and homological
degree `b`; there is none but zero unless `j` is a natural number. The shift by `2 j` is the
degree of `Λ^j V`, the `e_i` having the degree of the variables. -/
def mellitCochain (a j b : ℤ) : Submodule k M.MellitCochains where
  carrier := {φ | ∀ p : ℕ,
    (∀ v, (φ p v : M.carrier) ∈ M.piece (a + 2 * j) b) ∧ ((p : ℤ) ≠ j → φ p = 0)}
  add_mem' := by
    intro φ ψ hφ hψ p
    refine ⟨fun v => add_mem ((hφ p).1 v) ((hψ p).1 v), fun hp => ?_⟩
    rw [Pi.add_apply, (hφ p).2 hp, (hψ p).2 hp, add_zero]
  zero_mem' := fun p => ⟨fun v => zero_mem _, fun _ => rfl⟩
  smul_mem' := by
    intro c φ hφ p
    refine ⟨fun v => Submodule.smul_mem _ c ((hφ p).1 v), fun hp => ?_⟩
    rw [Pi.smul_apply, (hφ p).2 hp, smul_zero]

/-- The cocycles of Hochschild degree `j`, internal degree `a` and homological degree `b`. -/
def mellitCocycle (a j b : ℤ) : Submodule k M.MellitCochains :=
  M.mellitCochain a j b ⊓ LinearMap.ker M.mellitD

/-- The coboundaries of Hochschild degree `j`, internal degree `a` and homological degree `b`:
the images of the cochains of Hochschild degree `j - 1`. -/
def mellitCoboundary (a j b : ℤ) : Submodule k M.MellitCochains :=
  (M.mellitCochain a (j - 1) b).map M.mellitD

set_option backward.inferInstanceAs.wrap false in
/-- The part of internal degree `a` of the `j`-th cohomology of the bimodule maps from the
complex on `V` to the term of `M` in homological degree `b`: cocycles modulo coboundaries. -/
def mellitHochschildCohomology (a j b : ℤ) : Type :=
  ↥(M.mellitCocycle a j b) ⧸
    (M.mellitCoboundary a j b).submoduleOf (M.mellitCocycle a j b)
deriving AddCommGroup, Module k

/-- The differential of `M` on the balanced part. -/
def balancedD : Module.End k M.balancedPart :=
  M.d.restrict fun _ => M.map_mem_balancedPart M.d M.d_xl_apply M.d_xr_apply

/-- The differential of `M` commutes with the action of `V`. -/
theorem balancedD_mellitTheta (v : mellitSpace k n) (m : M.balancedPart) :
    M.balancedD (M.mellitTheta v m) = M.mellitTheta v (M.balancedD m) := by
  induction v using Submodule.Quotient.induction_on with
  | _ c =>
    apply Subtype.ext
    rw [balancedD, LinearMap.coe_restrict_apply, coe_mellitTheta_mk, coe_mellitTheta_mk,
      LinearMap.coe_restrict_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, theta, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, M.d_xl_apply,
      M.d_xr_apply]

/-- Composition of the cochains with the differential of `M`. -/
def mellitCompD : M.MellitCochains →ₗ[k] M.MellitCochains :=
  LinearMap.pi fun p => LinearMap.compAlternatingMapₗ k M.balancedD ∘ₗ LinearMap.proj p

/-- Composition with the differential of `M` commutes with the differential of the cochains. -/
theorem mellitCompD_mellitD (φ : M.MellitCochains) :
    M.mellitCompD (M.mellitD φ) = M.mellitD (M.mellitCompD φ) := by
  funext p
  cases p with
  | zero => simp [mellitCompD, mellitD]
  | succ p =>
    refine AlternatingMap.ext fun v => ?_
    change M.balancedD
        (∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • M.mellitTheta (v i) (φ p (i.removeNth v))) =
      ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • M.mellitTheta (v i) (M.balancedD (φ p (i.removeNth v)))
    simp only [map_sum, map_zsmul, M.balancedD_mellitTheta]

/-- Composition with the differential of `M` maps cochains of homological degree `b` to cochains
of homological degree `b + 1`. -/
theorem mellitCompD_mem_mellitCochain (a j b b' : ℤ) (h : b + 1 = b')
    (φ : M.MellitCochains) (hφ : φ ∈ M.mellitCochain a j b) :
    M.mellitCompD φ ∈ M.mellitCochain a j b' := by
  subst h
  intro p
  refine ⟨fun v => M.d_mem _ _ _ ((hφ p).1 v), fun hp => ?_⟩
  change M.balancedD.compAlternatingMap (φ p) = 0
  rw [(hφ p).2 hp]
  exact LinearMap.compAlternatingMap_zero _

/-- Composition with the differential of `M` maps cocycles of homological degree `b` to cocycles
of homological degree `b + 1`. -/
theorem mellitCompD_mem_mellitCocycle (a j b b' : ℤ) (h : b + 1 = b')
    (φ : M.MellitCochains) (hφ : φ ∈ M.mellitCocycle a j b) :
    M.mellitCompD φ ∈ M.mellitCocycle a j b' := by
  have h2 : M.mellitD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  refine Submodule.mem_inf.mpr
    ⟨M.mellitCompD_mem_mellitCochain a j b b' h φ (Submodule.mem_inf.mp hφ).1, ?_⟩
  rw [LinearMap.mem_ker, ← M.mellitCompD_mellitD, h2, map_zero]

/-- Composition with the differential of `M` maps coboundaries to coboundaries. -/
theorem mellitCompD_mem_mellitCoboundary (a j b b' : ℤ) (h : b + 1 = b')
    (φ : M.MellitCochains) (hφ : φ ∈ M.mellitCoboundary a j b) :
    M.mellitCompD φ ∈ M.mellitCoboundary a j b' := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  exact ⟨M.mellitCompD ψ, M.mellitCompD_mem_mellitCochain a (j - 1) b b' h ψ hψ,
    (M.mellitCompD_mellitD ψ).symm⟩

/-- The map induced on Mellit's Hochschild cohomology by the differential of `M`, from
homological degree `b` to homological degree `b' = b + 1`. -/
def mellitHochschildMap (a j b b' : ℤ) (h : b + 1 = b') :
    M.mellitHochschildCohomology a j b →ₗ[k] M.mellitHochschildCohomology a j b' :=
  Submodule.mapQ _ _
    (M.mellitCompD.restrict (p := M.mellitCocycle a j b) (q := M.mellitCocycle a j b')
      (M.mellitCompD_mem_mellitCocycle a j b b' h))
    (fun φ hφ => M.mellitCompD_mem_mellitCoboundary a j b b' h φ.1 hφ)

/-- The induced maps compose to zero. -/
theorem mellitHochschildMap_comp (a j b b' b'' : ℤ) (h : b + 1 = b') (h' : b' + 1 = b'') :
    M.mellitHochschildMap a j b' b'' h' ∘ₗ M.mellitHochschildMap a j b b' h = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h0 : M.mellitCompD.restrict (M.mellitCompD_mem_mellitCocycle a j b' b'' h')
      (M.mellitCompD.restrict (M.mellitCompD_mem_mellitCocycle a j b b' h) φ) = 0 :=
    Subtype.ext <| funext fun p => AlternatingMap.ext fun v => Subtype.ext (M.d_d_apply _)
  exact (congrArg Submodule.Quotient.mk h0).trans rfl

end BimoduleComplex

end Soergel
