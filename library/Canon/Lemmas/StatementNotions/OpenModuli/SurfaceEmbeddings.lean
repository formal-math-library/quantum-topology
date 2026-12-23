/-
Composites, inverses and gluing of embeddings of families of Riemann surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.EmbeddingFamilies

/-!
# Embeddings and isomorphisms of families of surfaces

Embeddings of families of Riemann surfaces compose and can be glued.  The surfaces glued from two
others are determined up to isomorphism, and so gluing is associative.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsEmbedding.exists_desc`: gluing of embeddings.
* `StatementNotions.OpenModuli.SurfaceFamily.IsIso.exists_symm`, `IsIso.trans`.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- An open embedding of a surface sends discs and annuli to discs and annuli. -/
theorem IsExceptional.image {M N : Type} [TopologicalSpace M] [LocallyConnectedSpace M]
    [TopologicalSpace N] [T2Space N] {f : M → N} (hf : IsOpenEmbedding f) {x : M}
    (hx : IsExceptional x) : IsExceptional (f x) := by
  have hc : IsCompact (connectedComponent x) := by
    rw [isCompact_iff_compactSpace]
    rcases hx with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      exact e.symm.compactSpace
    · have h : IsCompact {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
        (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
      have : CompactSpace {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := isCompact_iff_compactSpace.1 h
      exact e.symm.compactSpace
  have himg : f '' connectedComponent x = connectedComponent (f x) := by
    refine Subset.antisymm ((isPreconnected_connectedComponent.image f
      hf.continuous.continuousOn).subset_connectedComponent
        (mem_image_of_mem f mem_connectedComponent)) ?_
    have hcl : IsClopen (f '' connectedComponent x) :=
      ⟨(hc.image hf.continuous).isClosed, hf.isOpenMap _ isOpen_connectedComponent⟩
    exact hcl.connectedComponent_subset (mem_image_of_mem f mem_connectedComponent)
  have e : connectedComponent x ≃ₜ connectedComponent (f x) :=
    (hf.toIsEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himg)
  exact hx.imp (fun ⟨h⟩ => ⟨e.symm.trans h⟩) fun ⟨h⟩ => ⟨e.symm.trans h⟩

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' γ δ : OpenClosedBoundary L} {n : ℕ}

instance (X : SurfaceFamily α β n) : LocallyConnectedSpace X.carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _

section Linear

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- If `A` and `B = C ∘ A` respect the orientations given by complex structures, so does `C`. -/
theorem exists_oriented_desc {I : E → E} {J : F → F} {K : G → G} {A : E → F} {B : E →ₗ[ℝ] G}
    {C : F →ₗ[ℝ] G} (h : ∀ v, C (A v) = B v)
    (hA : ∀ v, ∃ s t : ℝ, 0 < t ∧ A (I v) = s • A v + t • J (A v))
    (hB : ∀ v, ∃ s t : ℝ, 0 < t ∧ B (I v) = s • B v + t • K (B v)) (v : E) :
    ∃ s t : ℝ, 0 < t ∧ C (J (A v)) = s • C (A v) + t • K (C (A v)) := by
  obtain ⟨s, t, ht, e⟩ := hA v
  obtain ⟨s', t', ht', e'⟩ := hB v
  refine ⟨t⁻¹ * (s' - s), t⁻¹ * t', by positivity, ?_⟩
  have h1 : C (J (A v)) = t⁻¹ • (C (A (I v)) - s • C (A v)) := by
    rw [e, map_add, map_smul, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne',
      one_smul]
  rw [h1, h, h, e', mul_smul, mul_smul, ← smul_add, sub_smul]
  congr 1
  abel

end Linear

variable {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}
  {W : SurfaceFamily γ δ n}
  {φ : ExtendedSimplex n → X.carrier → Y.carrier} {ψ : ExtendedSimplex n → Y.carrier → Z.carrier}

namespace IsSmoothEmbedding

theorem isEmbeddingFamily (h : IsSmoothEmbedding X Y φ) : IsEmbeddingFamily φ := h.1

theorem oriented (h : IsSmoothEmbedding X Y φ) (b : ExtendedSimplex n) (x : X.carrier)
    (v : TangentSpace (𝓡∂ 2) x) : ∃ s t : ℝ, 0 < t ∧
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x (X.J b x v) = s • mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v +
        t • Y.J b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v) := h.2.1 b x v

theorem label (h : IsSmoothEmbedding X Y φ) (b : ExtendedSimplex n)
    (x : (𝓡∂ 2).boundary X.carrier) (y : (𝓡∂ 2).boundary Y.carrier) (hy : φ b x = y) :
    Y.label y = X.label x := h.2.2 b x y hy

theorem injective (h : IsSmoothEmbedding X Y φ) (b : ExtendedSimplex n) : Injective (φ b) :=
  h.isEmbeddingFamily.injective b

theorem mdifferentiableAt (h : IsSmoothEmbedding X Y φ) (b : ExtendedSimplex n) (x : X.carrier) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (φ b) x :=
  h.isEmbeddingFamily.mdifferentiableAt b x

theorem isExceptional (h : IsSmoothEmbedding X Y φ) (b : ExtendedSimplex n) {x : X.carrier}
    (hx : IsExceptional x) : IsExceptional (φ b x) :=
  hx.image (h.isEmbeddingFamily.isOpenEmbedding b)

theorem refl (X : SurfaceFamily α β n) : IsSmoothEmbedding X X fun _ x => x :=
  ⟨.refl _, fun b x v => ⟨0, 1, one_pos, by
    rw [show (fun x : X.carrier => x) = id from rfl]
    simp⟩, fun b x y h => by rw [show x = y from Subtype.ext h]⟩

theorem comp (hψ : IsSmoothEmbedding Y Z ψ) (hφ : IsSmoothEmbedding X Y φ) :
    IsSmoothEmbedding X Z fun b => ψ b ∘ φ b := by
  refine ⟨hψ.isEmbeddingFamily.comp hφ.isEmbeddingFamily, fun b x v => ?_, fun b x y h => ?_⟩
  · rw [mfderiv_comp x (hψ.mdifferentiableAt b _) (hφ.mdifferentiableAt b x)]
    obtain ⟨s, t, ht, e⟩ := hφ.oriented b x v
    obtain ⟨s', t', ht', e'⟩ := hψ.oriented b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v)
    refine ⟨s + t * s', t * t', by positivity, ?_⟩
    simp only [ContinuousLinearMap.comp_apply, comp_apply, e, map_add, map_smul, e', smul_add,
      add_smul, mul_smul, add_assoc]
  · rw [hψ.label b ⟨φ b x, (hφ.isEmbeddingFamily.mem_boundary_iff b).2 x.2⟩ y h, hφ.label b x _ rfl]

theorem oriented_of_comp (hφ : IsSmoothEmbedding X Y φ) (hψ : IsEmbeddingFamily ψ)
    (h : IsSmoothEmbedding X Z fun b => ψ b ∘ φ b) (b : ExtendedSimplex n) (x : X.carrier)
    (v : TangentSpace (𝓡∂ 2) (φ b x)) :
    ∃ s t : ℝ, 0 < t ∧ mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ b) (φ b x) (Y.J b (φ b x) v) =
      s • mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ b) (φ b x) v +
        t • Z.J b (ψ b (φ b x)) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ b) (φ b x) v) := by
  obtain ⟨v, rfl⟩ := hφ.isEmbeddingFamily.surjective_mfderiv b x v
  refine exists_oriented_desc (B := (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ b ∘ φ b) x).toLinearMap)
    (C := (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ b) (φ b x)).toLinearMap) (fun v => ?_) (hφ.oriented b x)
    (h.oriented b x) v
  exact (DFunLike.congr_fun (mfderiv_comp x (hψ.mdifferentiableAt b _)
    (hφ.mdifferentiableAt b x)) v).symm

/-- Embeddings of the two pieces of a surface that agree on the overlap are the restrictions of one
embedding. -/
theorem exists_desc {i : ExtendedSimplex n → X.carrier → W.carrier}
    {j : ExtendedSimplex n → Y.carrier → W.carrier} {f : ExtendedSimplex n → X.carrier → Z.carrier}
    {g : ExtendedSimplex n → Y.carrier → Z.carrier} (hi : IsSmoothEmbedding X W i)
    (hj : IsSmoothEmbedding Y W j) (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (hf : IsSmoothEmbedding X Z f) (hg : IsSmoothEmbedding Y Z g)
    (h : ∀ b x y, i b x = j b y ↔ f b x = g b y) :
    ∃ F : ExtendedSimplex n → W.carrier → Z.carrier, IsSmoothEmbedding W Z F ∧
      (∀ b x, F b (i b x) = f b x) ∧ ∀ b y, F b (j b y) = g b y := by
  obtain ⟨F, hF, h1, h2⟩ := hi.isEmbeddingFamily.exists_desc hj.isEmbeddingFamily hij
    hf.isEmbeddingFamily hg.isEmbeddingFamily h
  obtain rfl : f = fun b => F b ∘ i b := funext fun b => funext fun x => (h1 b x).symm
  obtain rfl : g = fun b => F b ∘ j b := funext fun b => funext fun y => (h2 b y).symm
  refine ⟨F, ⟨hF, fun b w v => ?_, fun b w p hp => ?_⟩, h1, h2⟩
  · rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hi.oriented_of_comp hF hf b x v
    · exact hj.oriented_of_comp hF hg b y v
  · obtain ⟨w, hw⟩ := w
    rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hi.label b ⟨x, (hi.isEmbeddingFamily.mem_boundary_iff b).1 hw⟩ ⟨i b x, hw⟩ rfl]
      exact hf.label b _ p hp
    · rw [hj.label b ⟨y, (hj.isEmbeddingFamily.mem_boundary_iff b).1 hw⟩ ⟨j b y, hw⟩ rfl]
      exact hg.label b _ p hp

end IsSmoothEmbedding

theorem IsHolomorphicAt.comp {b : ExtendedSimplex n} {x : X.carrier}
    (hψ : IsHolomorphicAt Y Z ψ b (φ b x)) (hφ : IsHolomorphicAt X Y φ b x)
    (h : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (φ b) x)
    (h' : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (ψ b) (φ b x)) :
    IsHolomorphicAt X Z (fun b => ψ b ∘ φ b) b x := fun v => by
  rw [mfderiv_comp x h' h]
  exact (congrArg _ (hφ v)).trans (hψ _)

/-- If `φ` and `ψ ∘ φ` are holomorphic, so is `ψ` on the image of `φ`. -/
theorem IsHolomorphicAt.of_comp {b : ExtendedSimplex n} {x : X.carrier}
    (hφ : IsHolomorphicAt X Y φ b x) (h : IsHolomorphicAt X Z (fun b => ψ b ∘ φ b) b x)
    (hs : IsSmoothEmbedding X Y φ) (h' : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (ψ b) (φ b x)) :
    IsHolomorphicAt Y Z ψ b (φ b x) := fun v => by
  obtain ⟨v, rfl⟩ := hs.isEmbeddingFamily.surjective_mfderiv b x v
  have h1 := h v
  rw [mfderiv_comp x h' (hs.mdifferentiableAt b x)] at h1
  exact (congrArg _ (hφ v)).symm.trans h1

namespace IsEmbedding

theorem isSmoothEmbedding (h : IsEmbedding X Y φ) : IsSmoothEmbedding X Y φ := h.1

theorem isEmbeddingFamily (h : IsEmbedding X Y φ) : IsEmbeddingFamily φ := h.1.1

theorem holomorphic (h : IsEmbedding X Y φ) (b : ExtendedSimplex n) (x : X.carrier) :
    IsHolomorphicAt X Y φ b x := h.2 b x

theorem label (h : IsEmbedding X Y φ) (b : ExtendedSimplex n) (x : (𝓡∂ 2).boundary X.carrier)
    (y : (𝓡∂ 2).boundary Y.carrier) (hy : φ b x = y) : Y.label y = X.label x := h.1.label b x y hy

theorem injective (h : IsEmbedding X Y φ) (b : ExtendedSimplex n) : Injective (φ b) :=
  h.1.injective b

theorem mdifferentiableAt (h : IsEmbedding X Y φ) (b : ExtendedSimplex n) (x : X.carrier) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (φ b) x := h.1.mdifferentiableAt b x

theorem refl (X : SurfaceFamily α β n) : IsEmbedding X X fun _ x => x :=
  ⟨.refl X, fun b x v => by
    rw [show (fun x : X.carrier => x) = id from rfl]
    simp⟩

theorem comp (hψ : IsEmbedding Y Z ψ) (hφ : IsEmbedding X Y φ) :
    IsEmbedding X Z fun b => ψ b ∘ φ b :=
  ⟨hψ.1.comp hφ.1, fun b x => (hψ.holomorphic b _).comp (hφ.holomorphic b x)
    (hφ.mdifferentiableAt b x) (hψ.mdifferentiableAt b _)⟩

/-- Holomorphic embeddings of the two pieces of a surface that agree on the overlap are the
restrictions of one holomorphic embedding. -/
theorem exists_desc {i : ExtendedSimplex n → X.carrier → W.carrier}
    {j : ExtendedSimplex n → Y.carrier → W.carrier} {f : ExtendedSimplex n → X.carrier → Z.carrier}
    {g : ExtendedSimplex n → Y.carrier → Z.carrier} (hi : IsEmbedding X W i)
    (hj : IsEmbedding Y W j) (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (hf : IsEmbedding X Z f) (hg : IsEmbedding Y Z g)
    (h : ∀ b x y, i b x = j b y ↔ f b x = g b y) :
    ∃ F : ExtendedSimplex n → W.carrier → Z.carrier, IsEmbedding W Z F ∧
      (∀ b x, F b (i b x) = f b x) ∧ ∀ b y, F b (j b y) = g b y := by
  obtain ⟨F, hF, h1, h2⟩ := hi.isSmoothEmbedding.exists_desc hj.isSmoothEmbedding hij
    hf.isSmoothEmbedding hg.isSmoothEmbedding h
  obtain rfl : f = fun b => F b ∘ i b := funext fun b => funext fun x => (h1 b x).symm
  obtain rfl : g = fun b => F b ∘ j b := funext fun b => funext fun y => (h2 b y).symm
  refine ⟨F, ⟨hF, fun b w => ?_⟩, h1, h2⟩
  rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact (hi.holomorphic b x).of_comp (hf.holomorphic b x) hi.isSmoothEmbedding
      (hF.mdifferentiableAt b _)
  · exact (hj.holomorphic b y).of_comp (hg.holomorphic b y) hj.isSmoothEmbedding
      (hF.mdifferentiableAt b _)

end IsEmbedding

namespace IsIso

variable {X Y Z : SurfaceFamily α β n} {φ : ExtendedSimplex n → X.carrier → Y.carrier}
  {ψ : ExtendedSimplex n → Y.carrier → Z.carrier}

theorem refl (X : SurfaceFamily α β n) : IsIso X X fun _ x => x where
  isSmoothEmbedding := .refl X
  surjective _ := surjective_id
  holomorphic b x _ := (IsEmbedding.refl X).holomorphic b x
  incoming _ _ _ := rfl
  outgoing _ _ _ := rfl

theorem isEmbeddingFamily (h : IsIso X Y φ) : IsEmbeddingFamily φ := h.isSmoothEmbedding.1

theorem injective (h : IsIso X Y φ) (b : ExtendedSimplex n) : Injective (φ b) :=
  h.isSmoothEmbedding.injective b

theorem mdifferentiableAt (h : IsIso X Y φ) (b : ExtendedSimplex n) (x : X.carrier) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (φ b) x := h.isSmoothEmbedding.mdifferentiableAt b x

theorem isExceptional_iff (h : IsIso X Y φ) (b : ExtendedSimplex n) {x : X.carrier} :
    IsExceptional (φ b x) ↔ IsExceptional x := by
  refine ⟨fun hx => ?_, h.isSmoothEmbedding.isExceptional b⟩
  let e := (h.isEmbeddingFamily.isOpenEmbedding b).toHomeomorphOfSurjective (h.surjective b)
  have hx' := hx.image e.symm.isOpenEmbedding
  rwa [show e.symm (φ b x) = x from e.symm_apply_apply x] at hx'

theorem trans (hφ : IsIso X Y φ) (hψ : IsIso Y Z ψ) : IsIso X Z fun b => ψ b ∘ φ b where
  isSmoothEmbedding := hψ.isSmoothEmbedding.comp hφ.isSmoothEmbedding
  surjective b := (hψ.surjective b).comp (hφ.surjective b)
  holomorphic b x hx := (hψ.holomorphic b _ ((hφ.isExceptional_iff b).not.2 hx)).comp
    (hφ.holomorphic b x hx) (hφ.mdifferentiableAt b x) (hψ.mdifferentiableAt b _)
  incoming i b z := by rw [comp_apply, hφ.incoming, hψ.incoming]
  outgoing i b z := by rw [comp_apply, hφ.outgoing, hψ.outgoing]

theorem exists_symm (hφ : IsIso X Y φ) : ∃ ψ : ExtendedSimplex n → Y.carrier → X.carrier,
    IsIso Y X ψ ∧ (∀ b x, ψ b (φ b x) = x) ∧ ∀ b y, φ b (ψ b y) = y := by
  obtain ⟨ψ, hψ, h, -⟩ := hφ.isSmoothEmbedding.exists_desc hφ.isSmoothEmbedding
    (fun b y => .inl (hφ.surjective b y)) (.refl X) (.refl X)
    fun b x y => (hφ.injective b).eq_iff
  have h' : ∀ b y, φ b (ψ b y) = y := fun b y => by
    obtain ⟨x, rfl⟩ := hφ.surjective b y
    exact congrArg _ (h b x)
  refine ⟨ψ, ⟨hψ, fun b x => ⟨_, h b x⟩, fun b y hy => ?_, fun i b z => ?_, fun i b z => ?_⟩,
    h, h'⟩
  · obtain ⟨x, rfl⟩ := hφ.surjective b y
    have hx := (hφ.isExceptional_iff b).not.1 hy
    refine (hφ.holomorphic b x hx).of_comp ?_ hφ.isSmoothEmbedding (hψ.mdifferentiableAt b _)
    rw [show (fun b => ψ b ∘ φ b) = fun _ x => x from funext fun b => funext (h b)]
    exact (IsEmbedding.refl X).holomorphic b x
  · rw [← hφ.incoming]
    exact h b _
  · rw [← hφ.outgoing]
    exact h b _

end IsIso

end SurfaceFamily

end StatementNotions.OpenModuli

end
