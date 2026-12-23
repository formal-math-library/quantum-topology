/-
The boundary of two 4-manifolds glued along solid tori, as a splice.
-/
import Canon.Lemmas.TopManifold.SolidTorusGluing

/-!
# The boundary of a gluing along solid tori is the splice

Let `i₁`, `i₂` embed `M₁`, `M₂` onto the boundaries of two compact 4-manifolds and let the space
`M` be covered by closed copies of `M₁` and `M₂` without the open solid tori `z₁`, `z₂`, meeting
as the two tori are matched.  Then `M` is the boundary of the manifold glued along the solid tori.

## Main results

* `TopManifold.SolidTorusGluing.exists_boundaryMap`: the embedding of `M` onto the boundary.
-/

open Set Function Topology Metric

namespace TopManifold.SolidTorusGluing

variable {M₁ M₂ M W₁ W₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M]
  [TopologicalSpace W₁] [TopologicalSpace W₂] [CompactSpace W₁] [CompactSpace W₂]

/-- The splice of the boundaries of two compact 4-manifolds embeds onto the boundary of their
gluing along the solid tori, by the two inclusions. -/
theorem exists_boundaryMap (hW₁ : IsTopologicalManifold 4 W₁) (hW₂ : IsTopologicalManifold 4 W₂)
    {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (hi₁ : IsEmbedding i₁) (hi₂ : IsEmbedding i₂)
    (hb₁ : range i₁ = boundary 4 W₁) (hb₂ : range i₂ = boundary 4 W₂)
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂)
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1) :
    ∃ i : C(M, Glued (i₁ ∘ z₁) (i₂ ∘ z₂)), IsEmbedding i ∧
      range i = boundary 4 (Glued (i₁ ∘ z₁) (i₂ ∘ z₂)) ∧
      (∀ x, i (a₁ x) = inlMap (i₁ ∘ z₁) (i₂ ∘ z₂) (i₁ x.1)) ∧
      ∀ y, i (a₂ y) = inrMap (i₁ ∘ z₁) (i₂ ∘ z₂) (i₂ y.1) := by
  have hj₁ : IsEmbedding (i₁ ∘ z₁) := hi₁.comp hz₁.isEmbedding
  have hj₂ : IsEmbedding (i₂ ∘ z₂) := hi₂.comp hz₂.isEmbedding
  have hs₁ : range (i₁ ∘ z₁) ⊆ boundary 4 W₁ := (range_comp_subset_range _ _).trans hb₁.subset
  have hs₂ : range (i₂ ∘ z₂) ⊆ boundary 4 W₂ := (range_comp_subset_range _ _).trans hb₂.subset
  have : CompactSpace M₁ := compactSpace_of_range_eq_boundary (n := 3) hW₁ hi₁ hb₁
  have : CompactSpace M₂ := compactSpace_of_range_eq_boundary (n := 3) hW₂ hi₂ hb₂
  have ho : IsOpen {u : Circle × ℂ | ‖u.2‖ < 1} :=
    isOpen_lt continuous_snd.norm continuous_const
  have : CompactSpace ↥(z₁ '' {u : Circle × ℂ | ‖u.2‖ < 1})ᶜ :=
    isCompact_iff_compactSpace.1 (hz₁.isOpenMap _ ho).isClosed_compl.isCompact
  have : CompactSpace ↥(z₂ '' {u : Circle × ℂ | ‖u.2‖ < 1})ᶜ :=
    isCompact_iff_compactSpace.1 (hz₂.isOpenMap _ ho).isClosed_compl.isCompact
  have := t2Space_glued hW₁ hj₁ hW₂ hj₂
  let φ : C(↥(z₁ '' {u : Circle × ℂ | ‖u.2‖ < 1})ᶜ ⊕
      ↥(z₂ '' {u : Circle × ℂ | ‖u.2‖ < 1})ᶜ, M) :=
    ⟨Sum.elim a₁ a₂, a₁.continuous.sumElim a₂.continuous⟩
  let ψ : C(↥(z₁ '' {u : Circle × ℂ | ‖u.2‖ < 1})ᶜ ⊕
      ↥(z₂ '' {u : Circle × ℂ | ‖u.2‖ < 1})ᶜ, Glued (i₁ ∘ z₁) (i₂ ∘ z₂)) :=
    ⟨Sum.elim (fun x => inlMap _ _ (i₁ x.1)) (fun y => inrMap _ _ (i₂ y.1)), by fun_prop⟩
  have hφs : Surjective φ := range_eq_univ.1 (by rw [← hcov, ← Sum.elim_range]; rfl)
  have hφ : IsQuotientMap φ :=
    (ha₁.isClosedMap.sumElim ha₂.isClosedMap).isQuotientMap φ.continuous hφs
  have hlr : ∀ x y, ψ (.inl x) = ψ (.inr y) ↔ a₁ x = a₂ y := by
    intro x y
    refine (inlMap_eq_inrMap_iff hj₁.injective hj₂.injective).trans ((hmeet x y).trans ?_).symm
    constructor
    · rintro ⟨u, hu, hx, hy⟩
      exact ⟨u, hu.le, congrArg i₁ hx, congrArg i₂ hy⟩
    · rintro ⟨u, hu, hx, hy⟩
      have hu' : ¬ ‖u.2‖ < 1 := fun h => x.2 ⟨u, h, hi₁.injective hx⟩
      exact ⟨u, le_antisymm hu (not_lt.1 hu'), hi₁.injective hx, hi₂.injective hy⟩
  have hker : ∀ p q, φ p = φ q ↔ ψ p = ψ q := by
    rintro (x | y) (x' | y')
    · exact (ha₁.injective.eq_iff).trans (Subtype.ext_iff.trans
        ((isClosedEmbedding_inlMap hW₁ hj₁ hW₂ hj₂).injective.comp hi₁.injective).eq_iff.symm)
    · exact (hlr x y').symm
    · exact eq_comm.trans ((hlr x' y).symm.trans eq_comm)
    · exact (ha₂.injective.eq_iff).trans (Subtype.ext_iff.trans
        ((isClosedEmbedding_inrMap hW₁ hj₁ hW₂ hj₂).injective.comp hi₂.injective).eq_iff.symm)
  let i := hφ.lift ψ fun p q h => (hker p q).1 h
  have hi : ∀ p, i (φ p) = ψ p := fun p =>
    DFunLike.congr_fun (hφ.lift_comp ψ fun p q h => (hker p q).1 h) p
  have hM : CompactSpace M := hφs.compactSpace φ.continuous
  have hinj : Injective i := by
    intro m m' h
    obtain ⟨p, rfl⟩ := hφs m
    obtain ⟨q, rfl⟩ := hφs m'
    rw [hi, hi] at h
    exact (hker p q).2 h
  refine ⟨i, (i.continuous.isClosedEmbedding hinj).isEmbedding, ?_, fun x => hi (.inl x),
    fun y => hi (.inr y)⟩
  rw [boundary_glued hW₁ hj₁ hs₁ hW₂ hj₂ hs₂, ← hb₁, ← hb₂,
    show range i = range ψ by rw [← hφs.range_comp]; exact congrArg range (funext hi)]
  show range (Sum.elim _ _) = _
  rw [Sum.elim_range, image_comp, image_comp, ← image_univ (f := i₁), ← image_univ (f := i₂),
    ← image_sdiff hi₁.injective, ← image_sdiff hi₂.injective, ← compl_eq_univ_sdiff,
    ← compl_eq_univ_sdiff, image_image, image_image]
  exact congrArg₂ (· ∪ ·) (image_eq_range (fun x => inlMap _ _ (i₁ x)) _).symm
    (image_eq_range (fun y => inrMap _ _ (i₂ y)) _).symm

end TopManifold.SolidTorusGluing
