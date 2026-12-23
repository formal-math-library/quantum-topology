import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial functions on the representations of a group in `SL₂`

The functions on the representations of a group in `SL₂` over a field that are polynomials in
the entries of the images form a subalgebra containing the traces. For a free group over an infinite
field it has no zero divisors, as every matrix of determinant one is a product of four elementary
ones, so that the representations are the image of an affine space under a polynomial map.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u w

variable (k : Type w) [Field k] (G : Type u) [Group G]

/-- The functions on the representations of `G` that are polynomials in the entries of the
images. -/
noncomputable def representationFunctions : Subalgebra k ((G →* SL(2, k)) → k) :=
  Algebra.adjoin k (Set.range fun x : G × Fin 2 × Fin 2 => fun ρ : G →* SL(2, k) =>
    (ρ x.1 : Matrix (Fin 2) (Fin 2) k) x.2.1 x.2.2)

variable {k G}

/-- The entries of the images are polynomial functions. -/
theorem entry_mem_representationFunctions (g : G) (a b : Fin 2) :
    (fun ρ : G →* SL(2, k) => (ρ g : Matrix (Fin 2) (Fin 2) k) a b) ∈
      representationFunctions k G :=
  Algebra.subset_adjoin ⟨(g, a, b), rfl⟩

/-- The trace of the image of an element is a polynomial function. -/
theorem trace_mem_representationFunctions (g : G) :
    (fun ρ : G →* SL(2, k) => (ρ g : Matrix (Fin 2) (Fin 2) k).trace) ∈
      representationFunctions k G := by
  have h := add_mem (entry_mem_representationFunctions (k := k) g 0 0)
    (entry_mem_representationFunctions (k := k) g 1 1)
  convert h using 1
  funext ρ
  simp [Matrix.trace_fin_two]

/-- A polynomial function on the representations of `G` is one on those of an isomorphic group. -/
theorem comp_mem_representationFunctions {G' : Type*} [Group G'] (e : G →* G')
    {f : (G →* SL(2, k)) → k} (hf : f ∈ representationFunctions k G) :
    (fun ρ : G' →* SL(2, k) => f (ρ.comp e)) ∈ representationFunctions k G' := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    exact entry_mem_representationFunctions (e x.1) x.2.1 x.2.2
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add f g _ _ hf hg => exact add_mem hf hg
  | mul f g _ _ hf hg => exact mul_mem hf hg

/-- If the polynomial functions on the representations of a group have no zero divisors, neither
have those of an isomorphic group. -/
theorem noZeroDivisors_representationFunctions_of_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G')
    [NoZeroDivisors (representationFunctions k G)] :
    NoZeroDivisors (representationFunctions k G') :=
  Function.Injective.noZeroDivisors
    (fun f => (⟨fun ρ => f.1 (ρ.comp e.symm.toMonoidHom),
      comp_mem_representationFunctions e.symm.toMonoidHom f.2⟩ : representationFunctions k G))
    (fun f f' h => Subtype.ext <| funext fun ρ => by
      have := congrFun (congrArg Subtype.val h) (ρ.comp e.toMonoidHom)
      simpa [MonoidHom.comp_assoc] using this)
    rfl fun _ _ => rfl

variable {R : Type*} [CommRing R]

/-- A product of four elementary matrices, lower and upper triangular in turn. -/
def elementaryProduct (x : Fin 4 → R) : SL(2, R) :=
  ⟨!![1 + x 1 * x 2, x 3 + x 1 * (x 2 * x 3 + 1);
      x 0 + (x 0 * x 1 + 1) * x 2, x 0 * x 3 + (x 0 * x 1 + 1) * (x 2 * x 3 + 1)], by
    rw [Matrix.det_fin_two_of]; ring⟩

/-- A ring homomorphism maps elementary products to elementary products. -/
theorem map_elementaryProduct {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 4 → R) :
    SpecialLinearGroup.map f (elementaryProduct x) = elementaryProduct (f ∘ x) := by
  ext a b
  change f ((elementaryProduct x : Matrix (Fin 2) (Fin 2) R) a b) = _
  fin_cases a <;> fin_cases b <;> simp [elementaryProduct]

/-- Over a field every matrix of determinant one is a product of four elementary matrices. -/
theorem elementaryProduct_surjective : Function.Surjective (elementaryProduct (R := k)) := by
  intro M
  have hd := M.2
  rw [Matrix.det_fin_two] at hd
  set a := (M : Matrix (Fin 2) (Fin 2) k) 0 0
  set b := (M : Matrix (Fin 2) (Fin 2) k) 0 1
  set c := (M : Matrix (Fin 2) (Fin 2) k) 1 0
  set d := (M : Matrix (Fin 2) (Fin 2) k) 1 1
  obtain ⟨w, hw⟩ : ∃ w : k, c - w * a ≠ 0 := by
    by_cases hc : c = 0
    · have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one
        (show a * d = 1 by linear_combination hd + b * hc)
      exact ⟨-1, by simpa [hc] using ha⟩
    · exact ⟨0, by simpa using hc⟩
  set x := (a - 1) / (c - w * a)
  set y := c - w * a with hy
  set z := (d - w * b - 1) / y
  have hxy : x * y = a - 1 := div_mul_cancel₀ _ hw
  have hyz : y * z = d - w * b - 1 := mul_div_cancel₀ _ hw
  have h01 : z + x * (y * z + 1) = b := mul_left_cancel₀ hw (by
    linear_combination hyz + (y * z + 1) * hxy + (a - 1) * hyz + hd - b * hy)
  refine ⟨![w, x, y, z], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change 1 + x * y = a
    linear_combination hxy
  · exact h01
  · change w + (w * x + 1) * y = c
    linear_combination w * hxy + hy
  · change w * z + (w * x + 1) * (y * z + 1) = d
    linear_combination w * h01 + hyz

/-- Over an infinite field the representations of a free group form an irreducible variety. -/
theorem noZeroDivisors_representationFunctions_of_isFreeGroup [Infinite k] [IsFreeGroup G] :
    NoZeroDivisors (representationFunctions k G) := by
  suffices h : NoZeroDivisors
      (representationFunctions k (FreeGroup (IsFreeGroup.Generators G))) from
    noZeroDivisors_representationFunctions_of_mulEquiv (IsFreeGroup.toFreeGroup G).symm
  let ι := IsFreeGroup.Generators G
  let T : ι → SL(2, MvPolynomial (ι × Fin 4) k) := fun i =>
    elementaryProduct fun j => MvPolynomial.X (i, j)
  let ψ : (ι × Fin 4 → k) → (FreeGroup ι →* SL(2, k)) := fun x =>
    (SpecialLinearGroup.map (MvPolynomial.eval x)).comp (FreeGroup.lift T)
  have hψ : Function.Surjective ψ := fun ρ => by
    choose x hx using fun i => elementaryProduct_surjective (k := k) (ρ (FreeGroup.of i))
    refine ⟨fun y => x y.1 y.2, FreeGroup.ext_hom _ _ fun i => ?_⟩
    simp [ψ, T, map_elementaryProduct, ← hx i, Function.comp_def]
  have key : ∀ f ∈ representationFunctions k (FreeGroup ι),
      ∃ p : MvPolynomial (ι × Fin 4) k, ∀ x, f (ψ x) = MvPolynomial.eval x p := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨⟨g, a, b⟩, rfl⟩ := hf
      exact ⟨(FreeGroup.lift T g : Matrix (Fin 2) (Fin 2) _) a b, fun x => rfl⟩
    | algebraMap r => exact ⟨MvPolynomial.C r, fun x => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro hf hg
      exact ⟨p + q, fun x => by simp [hp, hq]⟩
    | mul f g _ _ hf hg =>
      obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro hf hg
      exact ⟨p * q, fun x => by simp [hp, hq]⟩
  refine ⟨fun {f f'} h => ?_⟩
  obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro (key f.1 f.2) (key f'.1 f'.2)
  have hpq : p * q = 0 := MvPolynomial.funext fun x => by
    simpa [← hp, ← hq] using congrFun (congrArg Subtype.val h) (ψ x)
  refine (mul_eq_zero.1 hpq).imp (fun h0 => ?_) fun h0 => ?_ <;>
    refine Subtype.ext (funext fun ρ => ?_) <;> obtain ⟨x, rfl⟩ := hψ ρ
  · simp [hp, h0]
  · simp [hq, h0]

end Canon.CharacterVariety
