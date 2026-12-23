/-
Smooth isomorphisms of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback

/-!
# Smooth isomorphisms of families of surfaces

An isomorphism of families of surfaces without the condition that it be holomorphic.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsSmoothIso`
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ} {X Y Z : SurfaceFamily α β n}
  {φ : ExtendedSimplex n → X.carrier → Y.carrier} {ψ : ExtendedSimplex n → Y.carrier → Z.carrier}

/-- A smooth family of diffeomorphisms of the members of `X` with those of `Y` that respects
orientations, labels and collars. -/
structure IsSmoothIso (X Y : SurfaceFamily α β n)
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding X Y φ
  surjective : ∀ b, Surjective (φ b)
  incoming : ∀ i b z, φ b (X.incoming i b z) = Y.incoming i b z
  outgoing : ∀ j b z, φ b (X.outgoing j b z) = Y.outgoing j b z

theorem IsIso.isSmoothIso (h : IsIso X Y φ) : IsSmoothIso X Y φ :=
  ⟨h.isSmoothEmbedding, h.surjective, h.incoming, h.outgoing⟩

namespace IsSmoothIso

theorem refl (X : SurfaceFamily α β n) : IsSmoothIso X X fun _ x => x := (IsIso.refl X).isSmoothIso

theorem isEmbeddingFamily (h : IsSmoothIso X Y φ) : IsEmbeddingFamily φ := h.isSmoothEmbedding.1

theorem injective (h : IsSmoothIso X Y φ) (b : ExtendedSimplex n) : Injective (φ b) :=
  h.isSmoothEmbedding.injective b

theorem trans (hφ : IsSmoothIso X Y φ) (hψ : IsSmoothIso Y Z ψ) :
    IsSmoothIso X Z fun b => ψ b ∘ φ b where
  isSmoothEmbedding := hψ.isSmoothEmbedding.comp hφ.isSmoothEmbedding
  surjective b := (hψ.surjective b).comp (hφ.surjective b)
  incoming i b z := by rw [comp_apply, hφ.incoming, hψ.incoming]
  outgoing i b z := by rw [comp_apply, hφ.outgoing, hψ.outgoing]

/-- A left inverse of a smooth isomorphism is one. -/
theorem symm (hφ : IsSmoothIso X Y φ) {ψ : ExtendedSimplex n → Y.carrier → X.carrier}
    (h : ∀ b x, ψ b (φ b x) = x) : IsSmoothIso Y X ψ := by
  obtain ⟨ψ', hψ, h', -⟩ := hφ.isSmoothEmbedding.exists_desc hφ.isSmoothEmbedding
    (fun b y => .inl (hφ.surjective b y)) (.refl X) (.refl X)
    fun b x y => (hφ.injective b).eq_iff
  obtain rfl : ψ' = ψ := funext fun b => funext fun y => by
    obtain ⟨x, rfl⟩ := hφ.surjective b y
    rw [h, h']
  refine ⟨hψ, fun b x => ⟨_, h b x⟩, fun i b z => ?_, fun i b z => ?_⟩
  · rw [← hφ.incoming, h]
  · rw [← hφ.outgoing, h]

theorem comap (h : IsSmoothIso X Y φ) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsSmoothIso (X.comap θ) (Y.comap θ) fun b => φ (ExtendedSimplex.map θ b) where
  isSmoothEmbedding := h.isSmoothEmbedding.comap θ
  surjective _ := h.surjective _
  incoming i _ := h.incoming i _
  outgoing j _ := h.outgoing j _

end IsSmoothIso

/-- A left inverse of an isomorphism is one. -/
theorem IsIso.symm (hφ : IsIso X Y φ) {ψ : ExtendedSimplex n → Y.carrier → X.carrier}
    (h : ∀ b x, ψ b (φ b x) = x) : IsIso Y X ψ := by
  obtain ⟨ψ', hψ, h', -⟩ := hφ.exists_symm
  obtain rfl : ψ' = ψ := funext fun b => funext fun y => by
    obtain ⟨x, rfl⟩ := hφ.surjective b y
    rw [h, h']
  exact hψ

/-- A map that takes a collar to a collar is holomorphic there. -/
theorem IsSmoothEmbedding.isHolomorphicAt_collar {c : ExtendedSimplex n → halfAnnulus → X.carrier}
    {c' : ExtendedSimplex n → halfAnnulus → Y.carrier} {E E' : Set halfAnnulus}
    (h : IsSmoothEmbedding X Y φ) (hc : IsCollar X.J c E) (hc' : IsCollar Y.J c' E')
    (hcc : ∀ b z, φ b (c b z) = c' b z) (b : ExtendedSimplex n) (z : halfAnnulus) :
    IsHolomorphicAt X Y φ b (c b z) := fun v => by
  obtain ⟨v, rfl⟩ := hc.isEmbeddingFamily.surjective_mfderiv b z v
  have h1 : φ b ∘ c b = c' b := funext (hcc b)
  have h2 : ∀ w, mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) (c b z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (c b) z w) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (c' b) z w := fun w => by
    rw [← h1, mfderiv_comp z (h.mdifferentiableAt b _)
      (hc.isEmbeddingFamily.mdifferentiableAt b z)]
    rfl
  have h3 := hc'.holomorphic b z v
  rw [← h2 v, ← hcc b z] at h3
  exact (congrArg _ (hc.holomorphic b z v).symm).trans ((h2 _).trans h3)

end StatementNotions.OpenModuli.SurfaceFamily

end
