import Canon.TemperleyLieb.Presented
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The universal property of the presented Temperley–Lieb algebra

## Main results

* `TemperleyLiebB.PresentedTL.gen_mul_self`, `gen_mul_gen_mul_gen`, `gen_mul_gen_comm`: the
  relations between the generators.
* `TemperleyLiebB.PresentedTL.exists_algHom`, `algHom_ext`: elements of an algebra with these
  relations are the images of the generators under one homomorphism.
* `TemperleyLiebB.PresentedTL.exists_algEquiv_center`: the scalars may be taken in the centre.
-/

namespace TemperleyLiebB.PresentedTL

universe u v

variable {k : Type u} [CommRing k] {τ : k} {n : ℕ}

/-- The square of a generator. -/
theorem gen_mul_self (i : Fin (n - 1)) : gen k τ n i * gen k τ n i = τ • gen k τ n i := by
  have h := RingQuot.mkAlgHom_rel k (s := Rel k τ n) (Or.inr (Or.inr ⟨i, rfl, rfl⟩))
  rwa [map_mul, map_smul] at h

/-- A generator absorbs a neighbour placed between two copies of it. -/
theorem gen_mul_gen_mul_gen (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    gen k τ n i * gen k τ n j * gen k τ n i = gen k τ n i := by
  have h := RingQuot.mkAlgHom_rel k (s := Rel k τ n) (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩))
  rwa [map_mul, map_mul] at h

/-- Distant generators commute. -/
theorem gen_mul_gen_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 1 < j) :
    gen k τ n i * gen k τ n j = gen k τ n j * gen k τ n i := by
  have h := RingQuot.mkAlgHom_rel k (s := Rel k τ n) (Or.inl ⟨i, j, Or.inl h, rfl, rfl⟩)
  rwa [map_mul, map_mul] at h

variable {A : Type v} [Semiring A] [Algebra k A]

/-- Homomorphisms that agree on the generators are equal. -/
theorem algHom_ext {f g : PresentedTL k τ n →ₐ[k] A} (h : ∀ i, f (gen k τ n i) = g (gen k τ n i)) :
    f = g :=
  RingQuot.ringQuot_ext' k f g (FreeAlgebra.hom_ext (funext h))

/-- Elements with the relations are the images of the generators under a homomorphism. -/
theorem exists_algHom (a : Fin (n - 1) → A) (sq : ∀ i, a i * a i = τ • a i)
    (zigzag : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → a i * a j * a i = a i)
    (comm : ∀ i j : Fin (n - 1), (i : ℕ) + 1 < j → a i * a j = a j * a i) :
    ∃ f : PresentedTL k τ n →ₐ[k] A, ∀ i, f (gen k τ n i) = a i := by
  have h : ∀ ⦃x y⦄, Rel k τ n x y → FreeAlgebra.lift k a x = FreeAlgebra.lift k a y := by
    rintro x y (⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact hij.elim (comm i j) fun h => (comm j i h).symm
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, zigzag i j hij]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, sq]
  exact ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k a, h⟩, fun i =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ h _).trans (FreeAlgebra.lift_ι_apply a i)⟩

/-- **Central scalars.**  A ring that is the presented algebra over some commutative ring is so over
a subring of its centre. -/
theorem exists_algEquiv_center {A : Type v} [Ring A] [Algebra k A] (φ : PresentedTL k τ n ≃ₐ[k] A) :
    ∃ (R : Subring (Subring.center A)) (b : R) (ψ : PresentedTL R b n ≃ₐ[R] A),
      (b : A) = algebraMap k A τ ∧ ∀ i, ψ (gen R b n i) = φ (gen k τ n i) := by
  -- the scalars as elements of the centre
  let ι : k →+* Subring.center A := (algebraMap k A).codRestrict (Subring.center A) fun c =>
    Subring.mem_center_iff.2 fun x => (Algebra.commutes c x).symm
  let r : k →+* ι.range := ι.rangeRestrict
  let : Algebra k (PresentedTL ι.range (r τ) n) := Algebra.compHom _ r
  obtain ⟨f, hf⟩ := exists_algHom (k := ι.range) (τ := r τ) (fun i => φ (gen k τ n i))
    (fun i => by
      rw [← map_mul, gen_mul_self, map_smul, Algebra.smul_def, Algebra.smul_def]
      rfl)
    (fun i j h => by rw [← map_mul, ← map_mul, gen_mul_gen_mul_gen i j h])
    (fun i j h => by rw [← map_mul, ← map_mul, gen_mul_gen_comm i j h])
  obtain ⟨g, hg⟩ := exists_algHom (k := k) (τ := τ) (gen ι.range (r τ) n) gen_mul_self
    gen_mul_gen_mul_gen gen_mul_gen_comm
  let f' : PresentedTL ι.range (r τ) n →ₐ[k] A :=
    { (f : PresentedTL ι.range (r τ) n →+* A) with commutes' := fun c => f.commutes (r c) }
  let g' : A →ₐ[k] PresentedTL ι.range (r τ) n := g.comp φ.symm
  let h : A →ₐ[ι.range] PresentedTL ι.range (r τ) n :=
    { (g' : A →+* PresentedTL ι.range (r τ) n) with
      commutes' := by
        rintro ⟨_, c, rfl⟩
        exact g'.commutes c }
  have hfg : f'.comp g = φ := algHom_ext fun i => (congrArg f (hg i)).trans (hf i)
  refine ⟨ι.range, r τ, .ofAlgHom f h (AlgHom.ext fun x => ?_) (algHom_ext fun i => ?_), rfl, hf⟩
  · exact (DFunLike.congr_fun hfg (φ.symm x)).trans (φ.apply_symm_apply x)
  · exact (congrArg h (hf i)).trans ((congrArg g (φ.symm_apply_apply _)).trans (hg i))

end TemperleyLiebB.PresentedTL
