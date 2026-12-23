/-
Isomorphisms of families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Dictionary

/-!
# Isomorphisms of families of surfaces with open and closed boundaries

Isomorphisms compose, have inverses and can be pulled back along maps of vertices.
-/

open ChainFactorization Set Topology Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ}

instance (X : OpenClosedFamily α β n) : LocallyConnectedSpace X.carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _

namespace IsIso

variable {X Y Z : OpenClosedFamily α β n} {φ : ExtendedSimplex n → X.carrier → Y.carrier}
  {ψ : ExtendedSimplex n → Y.carrier → Z.carrier}

theorem refl (X : OpenClosedFamily α β n) : IsIso X X fun _ x => x := by
  have h : ∀ x : X.carrier, mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : X.carrier => x) x =
    ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 2) x) := fun x => mfderiv_id
  refine ⟨⟨.refl _, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x y e => ?_⟩, fun _ => surjective_id,
    fun b x _ v => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · rw [h]
    simp
  · rw [show x = y from Subtype.ext e]
  · rw [h]
    rfl

theorem isEmbeddingFamily (h : IsIso X Y φ) : IsEmbeddingFamily φ := h.isSmoothEmbedding.1

theorem isExceptional_iff (h : IsIso X Y φ) (b : ExtendedSimplex n) {x : X.carrier} :
    IsExceptional (φ b x) ↔ IsExceptional x := by
  have hφ := h.isEmbeddingFamily.isOpenEmbedding b
  refine ⟨fun hx => ?_, fun hx => hx.image hφ⟩
  let e := hφ.toHomeomorphOfSurjective (h.surjective b)
  have hx' := hx.image e.symm.isOpenEmbedding
  rwa [show e.symm (φ b x) = x from e.symm_apply_apply x] at hx'

theorem trans (hφ : IsIso X Y φ) (hψ : IsIso Y Z ψ) : IsIso X Z fun b => ψ b ∘ φ b := by
  have h : ∀ b x, mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ b ∘ φ b) x =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ b) (φ b x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x) := fun b x =>
    mfderiv_comp x (hψ.isEmbeddingFamily.mdifferentiableAt b _)
      (hφ.isEmbeddingFamily.mdifferentiableAt b x)
  refine ⟨⟨hψ.isEmbeddingFamily.comp hφ.isEmbeddingFamily, fun b x v => ?_, fun b x y e => ?_⟩,
    fun b => (hψ.surjective b).comp (hφ.surjective b), fun b x hx v => ?_, fun i b z => ?_,
    fun i b z => ?_⟩
  · rw [h]
    obtain ⟨s, t, ht, e⟩ := hφ.isSmoothEmbedding.2.1 b x v
    obtain ⟨s', t', ht', e'⟩ := hψ.isSmoothEmbedding.2.1 b (φ b x)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v)
    refine ⟨s + t * s', t * t', by positivity, ?_⟩
    simp only [ContinuousLinearMap.comp_apply, comp_apply, e, map_add, map_smul, e', smul_add,
      add_smul, mul_smul, add_assoc]
  · rw [hψ.isSmoothEmbedding.2.2 b ⟨φ b x, (hφ.isEmbeddingFamily.mem_boundary_iff b).2 x.2⟩ y e,
      hφ.isSmoothEmbedding.2.2 b x _ rfl]
  · rw [h]
    exact (congrArg _ (hφ.holomorphic b x hx v)).trans
      (hψ.holomorphic b _ ((hφ.isExceptional_iff b).not.2 hx) _)
  · rw [comp_apply, hφ.incoming, hψ.incoming]
  · rw [comp_apply, hφ.outgoing, hψ.outgoing]

/-- Isomorphisms of families have inverses. -/
theorem exists_symm (h : IsIso X Y φ) : ∃ ψ, IsIso Y X ψ ∧ ∀ b y, φ b (ψ b y) = y := by
  obtain ⟨ψ, hψ, h1⟩ := h.isEmbeddingFamily.exists_lift (.refl Y.carrier) (h.surjective · ·)
  have h2 : ∀ b x, ψ b (φ b x) = x := fun b x => h.isEmbeddingFamily.injective b (h1 b _)
  let D (b) (y : Y.carrier) : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ b) y
  let D' (b) (x : X.carrier) : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x
  let I (b) (x : X.carrier) : Plane →L[ℝ] Plane := X.J b x
  let J (b) (y : Y.carrier) : Plane →L[ℝ] Plane := Y.J b y
  have hD (b) (x : X.carrier) (v) : D b (φ b x) (D' b x v) = v := by
    have h3 := mfderiv_comp x (hψ.mdifferentiableAt b (φ b x))
      (h.isEmbeddingFamily.mdifferentiableAt b x)
    rw [show ψ b ∘ φ b = id from funext (h2 b), mfderiv_id] at h3
    exact (DFunLike.congr_fun h3 v).symm
  have hs (b) (y : Y.carrier) (v) : ∃ s t : ℝ, 0 < t ∧
      D b y (J b y v) = s • D b y v + t • I b (ψ b y) (D b y v) := by
    obtain ⟨x, rfl⟩ := h.surjective b y
    obtain ⟨v, rfl⟩ : ∃ w, D' b x w = v := h.isEmbeddingFamily.surjective_mfderiv b x v
    obtain ⟨s, t, ht, e⟩ : ∃ s t : ℝ, 0 < t ∧
      D' b x (I b x v) = s • D' b x v + t • J b (φ b x) (D' b x v) := h.isSmoothEmbedding.2.1 b x v
    have e' := congrArg (D b (φ b x)) e
    rw [map_add, map_smul, map_smul, hD, hD] at e'
    refine ⟨-(t⁻¹ * s), t⁻¹, inv_pos.2 ht, ?_⟩
    rw [hD, h2, e', smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, ← add_assoc,
      ← add_smul, neg_add_cancel, zero_smul, zero_add]
  have hh (b) (y : Y.carrier) (hy : ¬ IsExceptional y) (v) :
      D b y (J b y v) = I b (ψ b y) (D b y v) := by
    obtain ⟨x, rfl⟩ := h.surjective b y
    obtain ⟨v, rfl⟩ : ∃ w, D' b x w = v := h.isEmbeddingFamily.surjective_mfderiv b x v
    have e : D' b x (I b x v) = J b (φ b x) (D' b x v) :=
      h.holomorphic b x ((h.isExceptional_iff b).not.1 hy) v
    rw [hD, h2, ← e, hD]
  refine ⟨ψ, ⟨⟨hψ, hs, fun b y x hx => ?_⟩, fun b x => ⟨_, h2 b x⟩, hh, fun i b z => ?_,
    fun i b z => ?_⟩, h1⟩
  · exact (h.isSmoothEmbedding.2.2 b x y (by rw [← hx, h1])).symm
  · rw [← h.incoming, h2]
  · rw [← h.outgoing, h2]

theorem comap (θ : Fin (m + 1) → Fin (n + 1)) (h : IsIso X Y φ) :
    IsIso (X.comap θ) (Y.comap θ) fun b => φ (ExtendedSimplex.map θ b) where
  isSmoothEmbedding := ⟨h.isEmbeddingFamily.comap θ, fun _ => h.isSmoothEmbedding.2.1 _,
    fun _ => h.isSmoothEmbedding.2.2 _⟩
  surjective _ := h.surjective _
  holomorphic _ := h.holomorphic _
  incoming i _ := h.incoming i _
  outgoing j _ := h.outgoing j _

end IsIso

/-- Equal families are isomorphic. -/
theorem isIso_of_eq {X Y : OpenClosedFamily α β n} (h : X = Y) :
    IsIso X Y fun _ => cast (congrArg carrier h) := by
  subst h
  exact .refl X

end StatementNotions.OpenModuli.OpenClosedFamily
