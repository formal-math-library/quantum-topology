import Canon.Comodule.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Skeletal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Representatives of the simple comodules

A finite-dimensional comodule is known from the matrix of its coaction in a basis.  So there are as
many isomorphism classes as elements of a set in the universe of the coalgebra, and the simple
comodules have a family of representatives indexed there.

## Main results

* `SatakeTheory.nonempty_iso_of_coactionMatrix`: comodules with the same matrix are isomorphic.
* `SatakeTheory.small_skeleton_fdComod`: the isomorphism classes are a small set.
* `SatakeTheory.exists_simpleComodules`: representatives of the simple comodules.
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- **Comodules with the same matrix** of the coaction are isomorphic. -/
theorem nonempty_iso_of_coactionMatrix {V W : FDComod.{u, u} k A} {n : ℕ}
    (b : Module.Basis (Fin n) k V) (c : Module.Basis (Fin n) k W) (M : Fin n → Fin n → A)
    (hb : ∀ j, V.coact (b j) = ∑ i, b i ⊗ₜ[k] M i j)
    (hc : ∀ j, W.coact (c j) = ∑ i, c i ⊗ₜ[k] M i j) : Nonempty (V ≅ W) := by
  have key : ∀ {V W : FDComod.{u, u} k A} (b : Module.Basis (Fin n) k V)
      (c : Module.Basis (Fin n) k W), (∀ j, V.coact (b j) = ∑ i, b i ⊗ₜ[k] M i j) →
      (∀ j, W.coact (c j) = ∑ i, c i ⊗ₜ[k] M i j) →
        W.coact ∘ₗ (b.equiv c (Equiv.refl _)).toLinearMap =
          (b.equiv c (Equiv.refl _)).toLinearMap.rTensor A ∘ₗ V.coact := fun b c hb hc =>
    b.ext fun j => by simp [hb, hc]
  refine ⟨⟨FDComod.ofHom _ (key b c hb hc), FDComod.ofHom _ (key c b hc hb), ?_, ?_⟩⟩
  · exact FDComod.hom_ext (b.ext fun j => by simp)
  · exact FDComod.hom_ext (c.ext fun j => by simp)

/-- The coaction has a matrix in each basis. -/
theorem exists_coactionMatrix (V : FDComod.{u, u} k A) {n : ℕ} (b : Module.Basis (Fin n) k V) :
    ∃ M : Fin n → Fin n → A, ∀ j, V.coact (b j) = ∑ i, b i ⊗ₜ[k] M i j := by
  have key : ∀ t : V.carrier ⊗[k] A, ∃ m : Fin n → A, t = ∑ i, b i ⊗ₜ[k] m i := fun t => by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | tmul v a =>
      refine ⟨fun i => b.repr v i • a, ?_⟩
      conv_lhs => rw [← b.sum_repr v, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul _ _ _
    | add x y hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', rfl⟩ := hy
      exact ⟨m + m', by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  choose M hM using fun j => key (V.coact (b j))
  exact ⟨fun i j => M j i, hM⟩

variable (k A) in
/-- **The isomorphism classes of finite-dimensional comodules are a small set.** -/
theorem small_skeleton_fdComod : Small.{u} (Skeleton (FDComod.{u, u} k A)) := by
  choose M hM using fun V : FDComod.{u, u} k A =>
    exists_coactionMatrix V (Module.finBasis k V.carrier)
  let f (V : Skeleton (FDComod.{u, u} k A)) : Σ n : ℕ, Fin n → Fin n → A :=
    ⟨_, M ((fromSkeleton _).obj V)⟩
  refine small_of_injective (f := f) fun V W h => ?_
  have key : ∀ {V W : FDComod.{u, u} k A} {n m : ℕ} (b : Module.Basis (Fin n) k V)
      (c : Module.Basis (Fin m) k W) (M : Fin n → Fin n → A) (N : Fin m → Fin m → A),
      (∀ j, V.coact (b j) = ∑ i, b i ⊗ₜ[k] M i j) → (∀ j, W.coact (c j) = ∑ i, c i ⊗ₜ[k] N i j) →
        (⟨n, M⟩ : Σ n : ℕ, Fin n → Fin n → A) = ⟨m, N⟩ → Nonempty (V ≅ W) := by
    rintro V W n m b c M N hM hN h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq h
    exact nonempty_iso_of_coactionMatrix b c M hM hN
  obtain ⟨i⟩ := key _ _ _ _ (hM _) (hM _) h
  exact skeleton_skeletal _ ⟨(fromSkeleton _).preimageIso i⟩

variable (k A) in
/-- **Representatives of the simple comodules.** -/
theorem exists_simpleComodules : ∃ (Λ : Type u) (V : Λ → FDComod.{u, u} k A), (∀ l, Simple (V l)) ∧
    (∀ i j, Nonempty (V i ≅ V j) → i = j) ∧
      ∀ S : FDComod.{u, u} k A, Simple S → ∃ l, Nonempty (S ≅ V l) := by
  have := small_skeleton_fdComod k A
  let e := equivShrink.{u} (Skeleton (FDComod.{u, u} k A))
  let W (l : Shrink.{u} (Skeleton (FDComod.{u, u} k A))) := (fromSkeleton _).obj (e.symm l)
  refine ⟨{l // Simple (W l)}, fun l => W l.1, fun l => l.2, fun i j ⟨h⟩ => ?_, fun S hS => ?_⟩
  · exact Subtype.ext (e.symm.injective (skeleton_skeletal _ ⟨(fromSkeleton _).preimageIso h⟩))
  · obtain ⟨V, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := fromSkeleton (FDComod.{u, u} k A)) S
    have h : W (e V) = (fromSkeleton _).obj V :=
      congrArg (fromSkeleton _).obj (e.symm_apply_apply V)
    exact ⟨⟨e V, h ▸ Simple.of_iso i⟩, ⟨i.symm ≪≫ eqToIso h.symm⟩⟩

end SatakeTheory
