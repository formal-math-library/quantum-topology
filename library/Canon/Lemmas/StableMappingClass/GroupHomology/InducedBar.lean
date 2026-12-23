/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RepresentationTheory/Homological/Resolution.lean
  Copyright (c) 2022 Amelia Livingston. Authors: Amelia Livingston
-/
/-
The bar complex of a group, pushed forward to the group ring of a quotient.
-/
import Mathlib.RepresentationTheory.Homological.Resolution

/-!
# The bar complex induced along a homomorphism

For a homomorphism `p : E →* G` the complex `inducedBar k p` of `k`-linear representations of `G`
has in degree `n` the free representation on `Fin n → E`, and the differential of the bar complex
with the leading coefficient pushed to `G`:

`d [x₀, …, xₙ] = p x₀ • [x₁, …, xₙ] + ∑ (-1)ʲ⁺¹ • [x₀, …, xⱼ xⱼ₊₁, …, xₙ]`.

It is the tensor product `k[G] ⊗_{k[E]} Bar(E)`.  If `p` is onto with kernel `K`, it is the
complex of coinvariants of `Bar(E)` under `K`, so its homology is that of `K`, with the action of
`G` by conjugation.  For `p` the identity it is the bar complex of `G`.
-/

universe u

open CategoryTheory Finsupp Rep

noncomputable section

namespace StableMappingClass

variable (k : Type u) [CommRing k] {E G : Type u} [Group E] [Group G] (p : E →* G)

/-- The differential of the bar complex pushed forward along `p`. -/
def inducedBarD (n : ℕ) : Rep.free k G (Fin (n + 1) → E) ⟶ Rep.free k G (Fin n → E) :=
  Rep.freeLift k G _ fun x => single (fun i => x i.succ) (.single (p (x 0)) 1) +
    ∑ j : Fin (n + 1), single (j.contractNth (· * ·) x) (.single (1 : G) ((-1 : k) ^ (j.val + 1)))

/-- The value of the pushed forward differential on a generator times a group element. -/
theorem inducedBarD_single (n : ℕ) (x : Fin (n + 1) → E) (γ : G) (r : k) :
    (inducedBarD k p n).hom (single x (.single γ r)) =
      single (fun i => x i.succ) (.single (γ * p (x 0)) r) +
        ∑ j : Fin (n + 1),
          single (j.contractNth (· * ·) x) (.single γ (r * (-1 : k) ^ (j.val + 1))) := by
  simp [inducedBarD, map_sum, Finset.smul_sum, ← Representation.IntertwiningMap.toLinearMap_apply]

/-- The coefficientwise map of group rings along `p`, from the bar complex of `E`. -/
def inducedBarPush (n : ℕ) :
    ((Fin n → E) →₀ MonoidAlgebra k E) →ₗ[k] ((Fin n → E) →₀ MonoidAlgebra k G) :=
  Finsupp.mapRange.linearMap (MonoidAlgebra.mapDomainLinearMap k k p)

/-- The value of the map from the bar complex of `E` on a generator times a group element. -/
theorem inducedBarPush_single (n : ℕ) (x : Fin n → E) (e : E) (r : k) :
    inducedBarPush k p n (single x (.single e r)) = single x (.single (p e) r) := by
  simp [inducedBarPush]

/-- The pushed forward differential is the push-forward of the bar differential. -/
theorem inducedBarPush_d (n : ℕ) (v : (Fin (n + 1) → E) →₀ MonoidAlgebra k E) :
    inducedBarPush k p n ((barComplex.d k E n).hom v) =
      (inducedBarD k p n).hom (inducedBarPush k p (n + 1) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [single_add, map_add, ha, hb]
    | single e r =>
      rw [inducedBarPush_single, inducedBarD_single]
      simp [barComplex.d, map_sum, Finset.smul_sum, inducedBarPush_single, map_mul,
        ← Representation.IntertwiningMap.toLinearMap_apply]

/-- The squares of the pushed forward differential vanish. -/
theorem inducedBarD_comp (n : ℕ) : inducedBarD k p (n + 1) ≫ inducedBarD k p n = 0 := by
  refine free_ext k G _ _ _ fun x => ?_
  have h0 : barComplex.d k E (n + 1) ≫ barComplex.d k E n = 0 := by
    have h1 := (barComplex k E).d_comp_d (n + 1 + 1) (n + 1) n
    rwa [barComplex.d_def, barComplex.d_def] at h1
  have h : (barComplex.d k E n).hom ((barComplex.d k E (n + 1)).hom
      (single x (.single 1 1))) = 0 :=
    congrArg (fun f : Rep.free k E (Fin (n + 1 + 1) → E) ⟶ Rep.free k E (Fin n → E) =>
      f.hom (single x (.single 1 1))) h0
  have h' := congrArg (inducedBarPush k p n) h
  rw [inducedBarPush_d, inducedBarPush_d, map_zero, inducedBarPush_single, map_one] at h'
  simpa using h'

/-- **The bar complex of `E` induced along `p : E →* G`**: free representations of `G` on the
tuples of elements of `E`. -/
abbrev inducedBar : ChainComplex (Rep k G) ℕ :=
  ChainComplex.of (fun n => Rep.free k G (Fin n → E)) (inducedBarD k p)
    (fun n => inducedBarD_comp k p n)

/-- The differential of the induced complex. -/
theorem inducedBar_d (n : ℕ) : (inducedBar k p).d (n + 1) n = inducedBarD k p n := by
  simp [inducedBar]

end StableMappingClass
