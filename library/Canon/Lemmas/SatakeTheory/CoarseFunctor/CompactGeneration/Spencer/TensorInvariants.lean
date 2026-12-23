import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TensorConnection
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Forms and invariants of tensor products with a trivial factor

Let a Lie ring `H` act on a module `N` over a commutative ring `S`, linearly over `S`, and on
`E ⊗ N` through the second factor, where `E` is a finite projective module.  Then `E ⊗ N` is a
direct summand of a power of `N`, so that the invariants of `H` and the exactness of forms pass from
`N` to `E ⊗ N`.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.exists_diff_eq_of_tensor`: exactness of closed forms.
* `SatakeTheory.CoarseFunctor.Spencer.mem_range_lTensor_iff`: the invariants.
-/

universe u

noncomputable section

open ClassicalLanglands ClassicalLanglands.DeRhamForm
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

variable {S : Type*} {E N : Type u} [CommRing S] [AddCommGroup E] [Module S E] [AddCommGroup N]
  [Module S N]

section Coordinates

variable {n : ℕ} (f : (Fin n → S) →ₗ[S] E) (g : E →ₗ[S] Fin n → S)

variable (N) in
/-- A coordinate of the elements of a tensor product. -/
def tensorCoordinate (j : Fin n) : E ⊗[S] N →ₗ[S] N :=
  (TensorProduct.lid S N).toLinearMap.comp (((LinearMap.proj j).comp g).rTensor N)

@[simp]
theorem tensorCoordinate_tmul (j : Fin n) (x : E) (m : N) :
    tensorCoordinate N g j (x ⊗ₜ m) = g x j • m := by
  simp [tensorCoordinate]

/-- An element of the tensor product is given by its coordinates. -/
theorem sum_tmul_tensorCoordinate (h : f ∘ₗ g = .id) (t : E ⊗[S] N) :
    ∑ j, f (Pi.single j 1) ⊗ₜ[S] tensorCoordinate N g j t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
    have hx : ∑ j, g x j • (Pi.single j 1 : Fin n → S) = g x := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    simp only [tensorCoordinate_tmul, ← TensorProduct.smul_tmul, ← f.map_smul]
    rw [← TensorProduct.sum_tmul, ← map_sum, hx]
    exact congrArg (· ⊗ₜ[S] m) (LinearMap.congr_fun h x)
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, ht]

end Coordinates

variable {H : Type*} [LieRing H] [LieRingModule H N] [LieRingModule H (E ⊗[S] N)]
  (hN : ∀ (y : H) (s : S) (m : N), ⁅y, s • m⁆ = s • ⁅y, m⁆)
  (hE : ∀ (y : H) (x : E) (m : N), ⁅y, x ⊗ₜ[S] m⁆ = x ⊗ₜ ⁅y, m⁆)

include hN hE

theorem tensorCoordinate_lie {n : ℕ} (g : E →ₗ[S] Fin n → S) (j : Fin n) (y : H) (t : E ⊗[S] N) :
    tensorCoordinate N g j ⁅y, t⁆ = ⁅y, tensorCoordinate N g j t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => rw [hE, tensorCoordinate_tmul, tensorCoordinate_tmul, hN]
  | add s t hs ht => simp only [lie_add, map_add, hs, ht]

variable [Module.Finite S E] [Module.Projective S E]

/-- **The invariants of the tensor product** are the tensor product with the invariants. -/
theorem mem_range_lTensor_iff {M : Type*} [AddCommGroup M] [Module S M] {i : M →ₗ[S] N}
    (hi : ∀ m : N, m ∈ LinearMap.range i ↔ ∀ y : H, ⁅y, m⁆ = 0) (t : E ⊗[S] N) :
    t ∈ LinearMap.range (i.lTensor E) ↔ ∀ y : H, ⁅y, t⁆ = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x m => rw [LinearMap.lTensor_tmul, hE, (hi _).1 ⟨m, rfl⟩, TensorProduct.tmul_zero]
    | add s t hs ht => rw [map_add, lie_add, hs, ht, add_zero]
  · intro ht
    obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective S E
    rw [← sum_tmul_tensorCoordinate f g h t]
    refine sum_mem fun j _ => ?_
    obtain ⟨m, hm⟩ := (hi (tensorCoordinate N g j t)).2 fun y => by
      rw [← tensorCoordinate_lie hN hE, ht, map_zero]
    exact ⟨f (Pi.single j 1) ⊗ₜ m, by rw [LinearMap.lTensor_tmul, hm]⟩

variable {k : Type*} [CommRing k] [Algebra k S] [Module k E] [IsScalarTower k S E] [Module k N]
  [IsScalarTower k S N] [Module k H] [LieRingModule H k] [LieRinehartRing k H]
  [IsFlatConnection k H N] [IsFlatConnection k H (E ⊗[S] N)]

/-- **Exactness of forms** passes to the tensor product. -/
theorem exists_diff_eq_of_tensor {p : ℕ}
    (h : ∀ φ : H [⋀^Fin (p + 1)]→ₗ[k] N, diff (p + 1) φ = 0 → ∃ η, diff p η = φ)
    (φ : H [⋀^Fin (p + 1)]→ₗ[k] E ⊗[S] N) (hφ : diff (p + 1) φ = 0) : ∃ η, diff p η = φ := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective S E
  let a (j : Fin n) := (tensorCoordinate N g j).restrictScalars k
  let b (j : Fin n) := (TensorProduct.mk S E N (f (Pi.single j 1))).restrictScalars k
  have h₁ (j : Fin n) : ∃ η, diff p η = (a j).compAlternatingMap φ := by
    refine h _ ?_
    rw [Point.diff_compAlternatingMap (g := a j) (tensorCoordinate_lie hN hE g j), hφ]
    exact AlternatingMap.ext fun _ => map_zero (a j)
  choose η hη using h₁
  refine ⟨∑ j, (b j).compAlternatingMap (η j), AlternatingMap.ext fun v => ?_⟩
  rw [map_sum]
  refine (map_sum (AddMonoidHom.mk' (fun θ : H [⋀^Fin (p + 1)]→ₗ[k] E ⊗[S] N => θ v)
    fun _ _ => rfl) _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (sum_tmul_tensorCoordinate f g hfg (φ v)))
  rw [Point.diff_compAlternatingMap (g := b j) fun y m => (hE y _ m).symm, hη]
  rfl

end SatakeTheory.CoarseFunctor.Spencer

end
