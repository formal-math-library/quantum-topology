import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Maps on a product with a disjoint union

Two maps `M × P → Q` and `M' × P → Q'` combine to a map `(M ⊕ M') × P → Q ⊕ Q'`; it is an open
embedding, or a local diffeomorphism, if both are. This is how collars of disjoint unions arise.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology

namespace Canon.Manifold

section Topology

variable {M M' P Q Q' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace Q']

/-- The map `(M ⊕ M') × P → Q ⊕ Q'` given by `f` on the first summand and `g` on the second. -/
def sumProdMap (f : M × P → Q) (g : M' × P → Q') : (M ⊕ M') × P → Q ⊕ Q' :=
  fun p ↦ Sum.elim (fun x ↦ Sum.inl (f (x, p.2))) (fun x ↦ Sum.inr (g (x, p.2))) p.1

omit [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace Q'] in
@[simp]
theorem sumProdMap_inl (f : M × P → Q) (g : M' × P → Q') (x : M) (t : P) :
    sumProdMap f g (Sum.inl x, t) = Sum.inl (f (x, t)) :=
  rfl

omit [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace Q'] in
@[simp]
theorem sumProdMap_inr (f : M × P → Q) (g : M' × P → Q') (x : M') (t : P) :
    sumProdMap f g (Sum.inr x, t) = Sum.inr (g (x, t)) :=
  rfl

theorem isOpenEmbedding_sumProdMap {f : M × P → Q} {g : M' × P → Q'} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) : IsOpenEmbedding (sumProdMap f g) := by
  have h : sumProdMap f g =
      Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g) ∘ Homeomorph.sumProdDistrib := by
    funext ⟨x, t⟩
    cases x <;> rfl
  rw [h]
  refine IsOpenEmbedding.comp ?_ Homeomorph.sumProdDistrib.isOpenEmbedding
  exact (IsOpenEmbedding.inl.comp hf).sumElim (IsOpenEmbedding.inr.comp hg)
    (Injective.sumElim (Sum.inl_injective.comp hf.injective) (Sum.inr_injective.comp hg.injective)
      fun _ _ ↦ Sum.inl_ne_inr)

omit [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace Q'] in
theorem range_sumProdMap (f : M × P → Q) (g : M' × P → Q') :
    range (sumProdMap f g) = Sum.inl '' range f ∪ Sum.inr '' range g := by
  ext q
  constructor
  · rintro ⟨⟨x | x, t⟩, rfl⟩
    · exact Or.inl ⟨_, mem_range_self (x, t), rfl⟩
    · exact Or.inr ⟨_, mem_range_self (x, t), rfl⟩
  · rintro (⟨_, ⟨⟨x, t⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨x, t⟩, rfl⟩, rfl⟩)
    · exact ⟨(Sum.inl x, t), rfl⟩
    · exact ⟨(Sum.inr x, t), rfl⟩

end Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] {HP : Type*} [TopologicalSpace HP]
  {K : ModelWithCorners 𝕜 EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace 𝕜 EQ] {HQ : Type*} [TopologicalSpace HQ]
  {J : ModelWithCorners 𝕜 EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
  {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace HQ Q'] {n : ℕ∞ω}

theorem isLocalDiffeomorph_sumProdMap [IsManifold I n M] [IsManifold I n M'] [IsManifold K n P]
    {f : M × P → Q} {g : M' × P → Q'} (hf : IsLocalDiffeomorph (I.prod K) J n f)
    (hg : IsLocalDiffeomorph (I.prod K) J n g) :
    IsLocalDiffeomorph (I.prod K) J n (sumProdMap f g) := by
  have hid : IsLocalDiffeomorph K K n (id : P → P) := (Diffeomorph.refl K P n).isLocalDiffeomorph
  rintro ⟨x | x, t⟩
  · have hj : IsLocalDiffeomorphAt (I.prod K) (I.prod K) n
        (Prod.map (@Sum.inl M M') (id : P → P)) (x, t) :=
      (isLocalDiffeomorph_inl x).prodMap (hid t)
    have h := IsLocalDiffeomorphAt.comp (K := J) (P := Q ⊕ Q') (hf (x, t))
      (isLocalDiffeomorph_inl (M' := Q') (f (x, t)))
    have h' := IsLocalDiffeomorphAt.comp (K := J) (P := Q ⊕ Q') hj.localInverse_isLocalDiffeomorphAt
      (by rw [hj.localInverse_left_inv hj.localInverse_mem_target]; exact h)
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hj.localInverse.open_source.mem_nhds hj.localInverse_mem_source] with p hp
    conv_lhs => rw [← hj.localInverse_right_inv hp]
    rfl
  · have hj : IsLocalDiffeomorphAt (I.prod K) (I.prod K) n
        (Prod.map (@Sum.inr M M') (id : P → P)) (x, t) :=
      (isLocalDiffeomorph_inr x).prodMap (hid t)
    have h := IsLocalDiffeomorphAt.comp (K := J) (P := Q ⊕ Q') (hg (x, t))
      (isLocalDiffeomorph_inr (M' := Q) (g (x, t)))
    have h' := IsLocalDiffeomorphAt.comp (K := J) (P := Q ⊕ Q') hj.localInverse_isLocalDiffeomorphAt
      (by rw [hj.localInverse_left_inv hj.localInverse_mem_target]; exact h)
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hj.localInverse.open_source.mem_nhds hj.localInverse_mem_source] with p hp
    conv_lhs => rw [← hj.localInverse_right_inv hp]
    rfl

end Canon.Manifold
