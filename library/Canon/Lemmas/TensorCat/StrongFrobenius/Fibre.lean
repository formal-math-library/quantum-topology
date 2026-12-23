/-
Dimensions for vector spaces as a module category over graded vector spaces.
-/
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecGDual

/-!
# Vector spaces over graded vector spaces: dimensions

For a finite group `G`, finite-dimensional vector spaces are a module category over the
`G`-graded vector spaces through the forgetful functor (`TensorCat.VecG.forgetAction`). The
lemmas of this file compute the quantities that enter a dimension function on it; none of
them mentions a dimension function.

* `VecG.FPdim_eq_card`: the Frobenius–Perron dimension of a graded vector space is the number
  of elements of a homogeneous basis.
* `VecG.finrank_forgetAction`: the dimension of `X ⊙ₗ m` is `FPdim X` times the dimension
  of `m`.
* `finrank_bicone_fgModuleCat`: the dimension of vector spaces is additive on finite direct
  sums.
* `finsum_simpleClass_fgModuleCat`, `finsum_simpleClass_fgModuleCat_pow`: a sum over the
  classes of simple vector spaces has one term, the value at the ground field.
* `finrank_pos_of_simple_fgModuleCat`, `mul_finrank_bicone_fgModuleCat`,
  `VecG.mul_finrank_forgetAction`: a constant multiple of the dimension is positive on simple
  vector spaces when the constant is, additive, and multiplied by `FPdim X` under the action
  of `X`.
* `VecG.exists_hom_ne_zero_forgetAction`: any two simple vector spaces are connected by the
  forgetful action.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open TensorCat.FrobeniusPerron

universe u v

section Vec

variable (k : Type u) [Field k]

attribute [local instance] fgModuleCat_isFusion

/-- The dimension of finite-dimensional vector spaces is additive on finite direct sums. -/
theorem finrank_bicone_fgModuleCat {n : ℕ} {S : Fin n → FGModuleCat.{u} k} (b : Bicone S)
    (hb : b.IsBilimit) :
    (Module.finrank k b.pt : ℝ) = ∑ i, (Module.finrank k (S i) : ℝ) := by
  have h := FPdim_bicone k b hb
  simpa only [FPdim_fgModuleCat] using h

/-- A sum over the isomorphism classes of simple finite-dimensional vector spaces has a single
term: for a function with the same value at isomorphic vector spaces, it is the value at the
ground field. -/
theorem finsum_simpleClass_fgModuleCat (f : FGModuleCat.{u} k → ℝ)
    (hf : ∀ V W : FGModuleCat.{u} k, Nonempty (V ≅ W) → f V = f W) :
    ∑ᶠ a : SimpleClass (FGModuleCat.{u} k), f a.out = f (𝟙_ (FGModuleCat.{u} k)) := by
  have := fgModuleCat_simple_unit k
  have hsub : Subsingleton (SimpleClass (FGModuleCat.{u} k)) :=
    (Nat.card_eq_one_iff_unique.1 (rank_fgModuleCat k)).1
  have : Unique (SimpleClass (FGModuleCat.{u} k)) :=
    { default := SimpleClass.mk (𝟙_ (FGModuleCat.{u} k))
      uniq := fun a => Subsingleton.elim _ _ }
  rw [finsum_unique]
  exact hf _ _ (fgModuleCat_simple_iso_unit k _)

/-- A simple finite-dimensional vector space has positive dimension. -/
theorem finrank_pos_of_simple_fgModuleCat (m : FGModuleCat.{u} k) (hm : Simple m) :
    (0 : ℝ) < Module.finrank k m := by
  rw [fgModuleCat_finrank_eq_one_of_simple m]
  norm_num

/-- A constant multiple of the dimension of vector spaces is additive on finite direct
sums. -/
theorem mul_finrank_bicone_fgModuleCat (c : ℝ) {n : ℕ} {S : Fin n → FGModuleCat.{u} k}
    (b : Bicone S) (hb : b.IsBilimit) :
    c * Module.finrank k b.pt = ∑ i, c * (Module.finrank k (S i) : ℝ) := by
  rw [finrank_bicone_fgModuleCat k b hb, Finset.mul_sum]

/-- The powers of a constant multiple of the dimension, summed over the classes of simple
vector spaces, give the power of the constant: there is one class, that of a line. -/
theorem finsum_simpleClass_fgModuleCat_pow (c : ℝ) (e : ℕ) :
    ∑ᶠ a : SimpleClass (FGModuleCat.{u} k), (c * Module.finrank k a.out) ^ e = c ^ e := by
  have := fgModuleCat_simple_unit k
  rw [finsum_simpleClass_fgModuleCat k (fun V => (c * Module.finrank k V) ^ e)
    (fun V W ⟨i⟩ => by rw [(FGModuleCat.isoToLinearEquiv i).finrank_eq]),
    fgModuleCat_finrank_eq_one_of_simple (𝟙_ (FGModuleCat.{u} k)), Nat.cast_one, mul_one]

end Vec

namespace VecG

section Dimension

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The Frobenius–Perron dimension of a graded vector space is its dimension, the number of
elements of a homogeneous basis: it is a direct sum of that many one-dimensional objects. -/
theorem FPdim_eq_card (X : VecG k ω) : FPdim X = Fintype.card X.ι := by
  have hb := (Bicone.whiskerIsBilimitIff (decompBicone X) (Fintype.equivFin X.ι).symm).2
    (decompIsBilimit X)
  have h := FPdim_bicone k ((decompBicone X).whisker (Fintype.equivFin X.ι).symm) hb
  have h1 : ∀ i : Fin (Fintype.card X.ι),
      FPdim (((fun i => single k ω (X.deg i)) ∘ (Fintype.equivFin X.ι).symm) i) = 1 :=
    fun i => FPdim_single k ω _
  rw [Finset.sum_congr rfl fun i _ => h1 i] at h
  have h2 : FPdim X = ∑ _i : Fin (Fintype.card X.ι), (1 : ℝ) := h
  simpa using h2

end Dimension

section Action

variable (k : Type u) [Field k] (G : Type v) [Group G]

attribute [local instance] forgetAction

/-- For the forgetful action, the vector space `X ⊙ₗ m` is the space of families in `m`
indexed by a homogeneous basis of `X`, so its dimension is the number of elements of the basis
times the dimension of `m`. -/
theorem finrank_forgetAction (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (m : FGModuleCat.{u} k) :
    Module.finrank k (X ⊙ₗ m : FGModuleCat.{u} k) = Fintype.card X.ι * Module.finrank k m := by
  change Module.finrank k (X.ι → m) = _
  rw [Module.finrank_pi_fintype]
  simp

/-- For the forgetful action of the graded vector spaces of a finite group, a constant
multiple of the dimension of vector spaces takes `X ⊙ₗ m` to the Frobenius–Perron dimension
of `X` times its value at `m`. -/
theorem mul_finrank_forgetAction [Finite G] (c : ℝ)
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (m : FGModuleCat.{u} k) :
    c * Module.finrank k (X ⊙ₗ m : FGModuleCat.{u} k) = FPdim X * (c * Module.finrank k m) := by
  rw [finrank_forgetAction, FPdim_eq_card, Nat.cast_mul]
  ring

/-- With the forgetful action of graded vector spaces, any two simple vector spaces `m`, `n`
are connected: both are lines, and the unit object acts as the identity, so `𝟙 ⊙ₗ m` receives
an isomorphism from `n`. -/
theorem exists_hom_ne_zero_forgetAction (m n : FGModuleCat.{u} k) (hm : Simple m)
    (hn : Simple n) :
    ∃ (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (f : n ⟶ X ⊙ₗ m), f ≠ 0 := by
  obtain ⟨e⟩ := fgModuleCat_simple_iso_unit k m
  obtain ⟨e'⟩ := fgModuleCat_simple_iso_unit k n
  refine ⟨𝟙_ _, (e' ≪≫ e.symm ≪≫ (λₗ[VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)] m).symm).hom,
    fun h => ?_⟩
  exact Simple.not_isZero n (isZero_of_iso_hom_eq_zero _ h).1

end Action

end VecG

end TensorCat
