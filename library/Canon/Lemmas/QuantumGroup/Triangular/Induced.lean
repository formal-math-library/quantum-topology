import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Induced modules for the triangular decomposition of a quantum group

Abstract setting: a commutative ring `k`, an index type `I`, an additive commutative group `L`
(the lattice of group-like generators), multiplicative characters `χ i : L → k`, elements
`α i : L` and scalars `c i : k`.  A *Borel module* is a `k`-module `N` with operators
`e i`, `g μ` satisfying `g 0 = 1`, `g (μ + ν) = g μ ∘ g ν` and `g μ ∘ e i = χ i μ • e i ∘ g μ`.

On `List I →₀ N` (words in lowering operators applied to `N`) we construct operators
`fOp j`, `gOp μ`, `eOp i` which satisfy all relations of a quantised enveloping algebra
except the Serre relations:

* `gOp 0 = 1`, `gOp (μ + ν) = gOp μ ∘ gOp ν`;
* `gOp μ ∘ fOp j = χ j (-μ) • fOp j ∘ gOp μ`;
* `gOp μ ∘ eOp i = χ i μ • eOp i ∘ gOp μ`;
* `eOp i ∘ fOp j - fOp j ∘ eOp i = δ_ij c i • (gOp (α i) - gOp (-α i))`.
-/

noncomputable section

namespace QuantumGroup.Triangular

/-- Characters, simple-root elements and commutator scalars: the data entering the
relations of a quantised enveloping algebra other than the Serre relations. -/
structure Datum (k I L : Type*) [CommRing k] [AddCommGroup L] where
  /-- the character by which `K μ` rescales `E i` -/
  χ : I → L → k
  χ_zero : ∀ i, χ i 0 = 1
  χ_add : ∀ i μ ν, χ i (μ + ν) = χ i μ * χ i ν
  /-- the lattice element `α i` with `K i = K (α i)` -/
  α : I → L
  /-- the scalar in `E i F i - F i E i = c i (K i - K i⁻¹)` -/
  c : I → k

variable {k I L : Type*} [CommRing k] [AddCommGroup L]

namespace Datum

variable (D : Datum k I L)

theorem χ_mul_neg (i : I) (μ : L) : D.χ i μ * D.χ i (-μ) = 1 := by
  rw [← D.χ_add, add_neg_cancel, D.χ_zero]

theorem χ_neg_mul (i : I) (μ : L) : D.χ i (-μ) * D.χ i μ = 1 := by
  rw [mul_comm, D.χ_mul_neg]

/-- The character of a word: the product of the characters of its letters. -/
def wt (w : List I) (μ : L) : k := (w.map fun i => D.χ i μ).prod

@[simp] theorem wt_nil (μ : L) : D.wt [] μ = 1 := rfl

@[simp] theorem wt_cons (j : I) (w : List I) (μ : L) :
    D.wt (j :: w) μ = D.χ j μ * D.wt w μ := by
  simp [wt]

theorem wt_zero (w : List I) : D.wt w 0 = 1 := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [wt_cons, ih, D.χ_zero, mul_one]

theorem wt_add (w : List I) (μ ν : L) : D.wt w (μ + ν) = D.wt w μ * D.wt w ν := by
  induction w with
  | nil => simp
  | cons j w ih => rw [wt_cons, wt_cons, wt_cons, ih, D.χ_add]; ring

/-- A module over the non-negative part: operators `e i` and `g μ` on `N` with
`g` a representation of `L` and `g μ ∘ e i = χ i μ • e i ∘ g μ`. -/
structure BorelModule (N : Type*) [AddCommGroup N] [Module k N] where
  /-- the raising operators -/
  e : I → N →ₗ[k] N
  /-- the group-like operators -/
  g : L → N →ₗ[k] N
  g_zero : g 0 = LinearMap.id
  g_add : ∀ μ ν, g (μ + ν) = g μ ∘ₗ g ν
  g_e : ∀ μ i, g μ ∘ₗ e i = D.χ i μ • (e i ∘ₗ g μ)

end Datum

section Induced

variable (D : Datum k I L) {N : Type*} [AddCommGroup N] [Module k N] (B : D.BorelModule N)

/-- The lowering operator `F j` on the induced module: prepend the letter `j`. -/
def fOp (k : Type*) [CommRing k] (N : Type*) [AddCommGroup N] [Module k N] (j : I) :
    (List I →₀ N) →ₗ[k] (List I →₀ N) :=
  Finsupp.lmapDomain N k (List.cons j)

/-- The group-like operator `K μ` on the induced module. -/
def gOp (μ : L) : (List I →₀ N) →ₗ[k] (List I →₀ N) :=
  Finsupp.lsum k fun w => Finsupp.lsingle w ∘ₗ (D.wt w (-μ) • B.g μ)

@[simp] theorem fOp_single (j : I) (w : List I) (n : N) :
    fOp k N j (Finsupp.single w n) = (Finsupp.single (j :: w) n : List I →₀ N) := by
  simp [fOp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp] theorem gOp_single (μ : L) (w : List I) (n : N) :
    gOp D B μ (Finsupp.single w n) = Finsupp.single w (D.wt w (-μ) • B.g μ n) := by
  simp [gOp]

theorem gOp_zero : gOp D B 0 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext fun n => ?_
  simp [D.wt_zero, B.g_zero]

theorem gOp_add (μ ν : L) : gOp D B (μ + ν) = gOp D B μ ∘ₗ gOp D B ν := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext fun n => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, gOp_single, neg_add, D.wt_add,
    B.g_add, map_smul, smul_smul]

theorem gOp_comm (μ ν : L) : gOp D B μ ∘ₗ gOp D B ν = gOp D B ν ∘ₗ gOp D B μ := by
  rw [← gOp_add, ← gOp_add, add_comm]

theorem gOp_fOp (μ : L) (j : I) :
    gOp D B μ ∘ₗ fOp k N j = D.χ j (-μ) • (fOp k N j ∘ₗ gOp D B μ) := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext fun n => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, fOp_single, gOp_single,
    LinearMap.smul_apply, Datum.wt_cons, ← Finsupp.smul_single]
  rw [map_smul, fOp_single, smul_smul]

variable [DecidableEq I]

/-- The raising operator `E i` on words, by recursion on the word: it commutes with the
first letter up to the term prescribed by the `E`-`F` relation. -/
def eAux (i : I) : List I → N →ₗ[k] (List I →₀ N)
  | [] => Finsupp.lsingle [] ∘ₗ B.e i
  | j :: w => fOp k N j ∘ₗ eAux i w +
      if i = j then D.c i • ((gOp D B (D.α i) - gOp D B (-D.α i)) ∘ₗ Finsupp.lsingle w) else 0

/-- The raising operator `E i` on the induced module. -/
def eOp (i : I) : (List I →₀ N) →ₗ[k] (List I →₀ N) :=
  Finsupp.lsum k (eAux D B i)

@[simp] theorem eOp_single_nil (i : I) (n : N) :
    eOp D B i (Finsupp.single [] n) = Finsupp.single [] (B.e i n) := by
  simp [eOp, eAux]

theorem eOp_single_cons (i j : I) (w : List I) (n : N) :
    eOp D B i (Finsupp.single (j :: w) n) = fOp k N j (eOp D B i (Finsupp.single w n)) +
      if i = j then D.c i • (gOp D B (D.α i) (Finsupp.single w n)
        - gOp D B (-D.α i) (Finsupp.single w n)) else 0 := by
  simp only [eOp, Finsupp.lsum_single, eAux, LinearMap.add_apply, LinearMap.comp_apply]
  split_ifs with h <;> simp

theorem eOp_fOp (i j : I) :
    eOp D B i ∘ₗ fOp k N j = fOp k N j ∘ₗ eOp D B i +
      if i = j then D.c i • (gOp D B (D.α i) - gOp D B (-D.α i)) else 0 := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext fun n => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, fOp_single, LinearMap.add_apply]
  rw [eOp_single_cons]
  split_ifs with h
  · simp
  · simp

theorem gOp_eOp (μ : L) (i : I) :
    gOp D B μ ∘ₗ eOp D B i = D.χ i μ • (eOp D B i ∘ₗ gOp D B μ) := by
  refine Finsupp.lhom_ext' fun w => ?_
  induction w with
  | nil =>
    refine LinearMap.ext fun n => ?_
    have h := LinearMap.congr_fun (B.g_e μ i) n
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    simp [h, Finsupp.smul_single]
  | cons j w ih =>
    refine LinearMap.ext fun n => ?_
    have ih' := LinearMap.congr_fun ih n
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply] at ih'
    have hgf : ∀ x, gOp D B μ (fOp k N j x) = D.χ j (-μ) • fOp k N j (gOp D B μ x) := fun x => by
      simpa using LinearMap.congr_fun (gOp_fOp D B μ j) x
    have hgg : ∀ ν x, gOp D B μ (gOp D B ν x) = gOp D B ν (gOp D B μ x) := fun ν x => by
      simpa using LinearMap.congr_fun (gOp_comm D B μ ν) x
    have key : (Finsupp.single (j :: w) (D.wt (j :: w) (-μ) • B.g μ n) : List I →₀ N)
        = D.χ j (-μ) • fOp k N j (gOp D B μ (Finsupp.single w n)) := by
      simp [Finsupp.smul_single, smul_smul]
    have key2 : (Finsupp.single w (D.wt (j :: w) (-μ) • B.g μ n) : List I →₀ N)
        = D.χ j (-μ) • gOp D B μ (Finsupp.single w n) := by
      simp [Finsupp.smul_single, smul_smul]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply]
    rw [gOp_single, eOp_single_cons, eOp_single_cons, map_add, hgf, ih', key2]
    split_ifs with h
    · subst h
      simp only [map_smul, map_sub, hgg, smul_add, smul_smul, smul_sub]
      have h1 := D.χ_mul_neg i μ
      have e1 : D.χ i μ * (D.c i * D.χ i (-μ)) = D.c i := by
        rw [mul_left_comm, h1, mul_one]
      have e2 : D.χ i (-μ) * D.χ i μ = D.χ i μ * D.χ i (-μ) := mul_comm _ _
      rw [e1, e2]
    · simp only [map_smul, add_zero, smul_smul, map_zero]
      rw [mul_comm]

end Induced

end QuantumGroup.Triangular

end
