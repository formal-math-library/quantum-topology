import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Parts of a tensor power cut out by labels

Let labelled submodules of `W` be given, and a condition on the tuples of labels. The pure tensors
of vectors with admissible labels span the part spanned by the products of basis vectors with
admissible labels, when the submodules are spanned by the basis vectors of their label. Isomorphisms
of all parts of two spaces with bases indexed and labelled alike glue to an isomorphism.

## Main definitions

* `Canon.labelledSpan`: the span of the pure tensors with admissible labels.

## Main results

* `Canon.labelledSpan_eq_span_image`, `Canon.finrank_labelledSpan`
* `Canon.exists_linearEquiv_of_fibres`: gluing.
-/

noncomputable section

open Module
open scoped TensorProduct

namespace Canon

variable {K W R : Type*} [CommRing K] [AddCommGroup W] [Module K W]

/-- The span of the pure tensors of vectors with admissible labels. -/
def labelledSpan (Q : R → Submodule K W) {n : ℕ} (P : (Fin n → R) → Prop) :
    Submodule K (⨂[K] _ : Fin n, W) :=
  Submodule.span K {x | ∃ r u, P r ∧ (∀ j, u j ∈ Q (r j)) ∧ x = PiTensorProduct.tprod K u}

theorem tprod_mem_labelledSpan {Q : R → Submodule K W} {n : ℕ} {P : (Fin n → R) → Prop}
    {r : Fin n → R} (hr : P r) {u : Fin n → W} (hu : ∀ j, u j ∈ Q (r j)) :
    PiTensorProduct.tprod K u ∈ labelledSpan Q P :=
  Submodule.subset_span ⟨r, u, hr, hu, rfl⟩

variable {β : Type*} (b : Basis β K W) (lab : β → R) {Q : R → Submodule K W}
  (hQ : ∀ r, Q r = Submodule.span K (b '' (lab ⁻¹' {r}))) {n : ℕ} (P : (Fin n → R) → Prop)

include hQ

/-- The part is spanned by the products of basis vectors with admissible labels. -/
theorem labelledSpan_eq_span_image :
    labelledSpan Q P =
      Submodule.span K (Basis.piTensorProduct (fun _ : Fin n => b) '' {f | P (lab ∘ f)}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨r, u, hr, hu, rfl⟩
    refine (Basis.mem_span_image _).2 fun f hf => ?_
    rw [SetLike.mem_coe, Finsupp.mem_support_iff, Basis.piTensorProduct_repr_tprod_apply] at hf
    suffices h : lab ∘ f = r by simpa [Set.mem_ofPred_eq, h] using hr
    funext j
    by_contra hne
    refine hf (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    by_contra h0
    exact hne ((Basis.mem_span_image b).1 (hQ (r j) ▸ hu j) (Finsupp.mem_support_iff.2 h0))
  · rintro _ ⟨f, hf, rfl⟩
    rw [Basis.piTensorProduct_apply, SetLike.mem_coe]
    refine tprod_mem_labelledSpan (r := lab ∘ f) hf fun j => ?_
    rw [hQ]
    exact Submodule.subset_span ⟨f j, rfl, rfl⟩

/-- The dimension of a part is the number of admissibly labelled tuples of basis vectors. -/
theorem finrank_labelledSpan [Nontrivial K] [Fintype β] [DecidablePred P] :
    finrank K (labelledSpan Q P) =
      (Finset.univ.filter fun f : Fin n → β => P (lab ∘ f)).card := by
  classical
  rw [labelledSpan_eq_span_image b lab hQ P, Set.image_eq_range]
  exact (finrank_span_eq_card ((Basis.piTensorProduct fun _ : Fin n => b).linearIndependent.comp _
    Subtype.val_injective)).trans (Fintype.card_subtype _)

omit hQ

variable {M₁ M₂ ι κ J : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]

/-- Isomorphisms of the parts of two spaces with bases indexed and labelled alike, intertwining
operators that preserve the parts, glue to an isomorphism intertwining the operators. -/
theorem exists_linearEquiv_of_fibres (b₁ : Basis ι K M₁) (b₂ : Basis ι K M₂) (key : ι → κ)
    {X₁ : κ → Submodule K M₁} {X₂ : κ → Submodule K M₂}
    (h₁ : ∀ k, X₁ k = Submodule.span K (b₁ '' (key ⁻¹' {k})))
    (h₂ : ∀ k, X₂ k = Submodule.span K (b₂ '' (key ⁻¹' {k})))
    {p₁ : J → Module.End K M₁} {p₂ : J → Module.End K M₂} (Θ : ∀ k, X₂ k ≃ₗ[K] X₁ k)
    (hΘ : ∀ k j (x : X₂ k), ∃ (h : p₂ j x ∈ X₂ k),
      (Θ k ⟨p₂ j x, h⟩ : M₁) = p₁ j (Θ k x)) :
    ∃ G : M₁ ≃ₗ[K] M₂, ∀ j x, G (p₁ j x) = p₂ j (G x) := by
  have mem₁ : ∀ f, b₁ f ∈ X₁ (key f) := fun f =>
    (h₁ _).symm ▸ Submodule.subset_span ⟨f, rfl, rfl⟩
  have mem₂ : ∀ f, b₂ f ∈ X₂ (key f) := fun f =>
    (h₂ _).symm ▸ Submodule.subset_span ⟨f, rfl, rfl⟩
  let G : M₁ →ₗ[K] M₂ := b₁.constr K fun f => ((Θ (key f)).symm ⟨b₁ f, mem₁ f⟩ : M₂)
  let H : M₂ →ₗ[K] M₁ := b₂.constr K fun f => (Θ (key f) ⟨b₂ f, mem₂ f⟩ : M₁)
  have hG : ∀ k, ∀ x : X₁ k, G x = (Θ k).symm x := fun k x => by
    obtain ⟨x, hx⟩ := x
    induction (h₁ k ▸ hx : x ∈ Submodule.span K _) using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, rfl⟩ := hy
      obtain rfl : key f = k := hf
      exact b₁.constr_basis K _ f
    | zero => rw [map_zero]; exact (congrArg Subtype.val (map_zero (Θ k).symm)).symm
    | add y z hy hz iy iz =>
      rw [map_add, iy ((h₁ k).symm ▸ hy), iz ((h₁ k).symm ▸ hz)]
      exact congrArg Subtype.val (map_add (Θ k).symm ⟨y, (h₁ k).symm ▸ hy⟩ ⟨z, _⟩).symm
    | smul r y hy iy =>
      rw [map_smul, iy ((h₁ k).symm ▸ hy)]
      exact congrArg Subtype.val (map_smul (Θ k).symm r ⟨y, (h₁ k).symm ▸ hy⟩).symm
  have hH : ∀ k, ∀ x : X₂ k, H x = Θ k x := fun k x => by
    obtain ⟨x, hx⟩ := x
    induction (h₂ k ▸ hx : x ∈ Submodule.span K _) using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, rfl⟩ := hy
      obtain rfl : key f = k := hf
      exact b₂.constr_basis K _ f
    | zero => rw [map_zero]; exact (congrArg Subtype.val (map_zero (Θ k))).symm
    | add y z hy hz iy iz =>
      rw [map_add, iy ((h₂ k).symm ▸ hy), iz ((h₂ k).symm ▸ hz)]
      exact congrArg Subtype.val (map_add (Θ k) ⟨y, (h₂ k).symm ▸ hy⟩ ⟨z, _⟩).symm
    | smul r y hy iy =>
      rw [map_smul, iy ((h₂ k).symm ▸ hy)]
      exact congrArg Subtype.val (map_smul (Θ k) r ⟨y, (h₂ k).symm ▸ hy⟩).symm
  have hGH : G ∘ₗ H = LinearMap.id := b₂.ext fun f => by
    simp [H, hG, b₂.constr_basis]
  have hHG : H ∘ₗ G = LinearMap.id := b₁.ext fun f => by
    simp [G, hH, b₁.constr_basis]
  refine ⟨LinearEquiv.ofLinearMap G H hGH hHG, fun j x => ?_⟩
  refine LinearMap.congr_fun (f := G ∘ₗ p₁ j) (g := p₂ j ∘ₗ G) (b₁.ext fun f => ?_) x
  obtain ⟨h, e⟩ := hΘ (key f) j ((Θ (key f)).symm ⟨b₁ f, mem₁ f⟩)
  rw [LinearEquiv.apply_symm_apply] at e
  simp only [LinearMap.comp_apply]
  rw [← e, hG, LinearEquiv.symm_apply_apply, hG (key f) ⟨b₁ f, mem₁ f⟩]

section Glue

variable {W₁ W₂ J Λ : Type*} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]

/-- Isomorphisms of the parts of two tensor powers with a given invariant of the labels, for bases
indexed and labelled alike, glue to an isomorphism of the tensor powers. -/
theorem exists_linearEquiv_of_labelled {β : Type*} (b₁ : Basis β K W₁) (b₂ : Basis β K W₂)
    (lab : β → R) {Q₁ : R → Submodule K W₁} {Q₂ : R → Submodule K W₂}
    (h₁ : ∀ r, Q₁ r = Submodule.span K (b₁ '' (lab ⁻¹' {r})))
    (h₂ : ∀ r, Q₂ r = Submodule.span K (b₂ '' (lab ⁻¹' {r}))) {n : ℕ}
    (key : (Fin n → R) → Λ) {p₁ : J → Module.End K (⨂[K] _ : Fin n, W₁)}
    {p₂ : J → Module.End K (⨂[K] _ : Fin n, W₂)}
    (h : ∀ f : Fin n → β, ∃ Θ : labelledSpan Q₂ (fun r => key r = key (lab ∘ f)) ≃ₗ[K]
        labelledSpan Q₁ (fun r => key r = key (lab ∘ f)),
      ∀ j x, ∃ hx : p₂ j x.1 ∈ labelledSpan Q₂ (fun r => key r = key (lab ∘ f)),
        (Θ ⟨p₂ j x.1, hx⟩ : ⨂[K] _ : Fin n, W₁) = p₁ j (Θ x)) :
    ∃ G : (⨂[K] _ : Fin n, W₁) ≃ₗ[K] ⨂[K] _ : Fin n, W₂,
      ∀ j x, G (p₁ j x) = p₂ j (G x) := by
  -- the realised values of the invariant
  let key' : (Fin n → β) → Set.range (fun f : Fin n → β => key (lab ∘ f)) :=
    fun f => ⟨key (lab ∘ f), f, rfl⟩
  have hfib : ∀ k : Set.range (fun f : Fin n → β => key (lab ∘ f)),
      {f : Fin n → β | key (lab ∘ f) = k.1} = key' ⁻¹' {k} := fun k =>
    Set.ext fun f => (Subtype.ext_iff (a1 := key' f) (a2 := k)).symm
  have s₁ : ∀ k, labelledSpan Q₁ (fun r => key r = (k : Set.range _).1) = Submodule.span K
      (Basis.piTensorProduct (fun _ : Fin n => b₁) '' (key' ⁻¹' {k})) := fun k => by
    rw [labelledSpan_eq_span_image b₁ lab h₁, hfib]
  have s₂ : ∀ k, labelledSpan Q₂ (fun r => key r = (k : Set.range _).1) = Submodule.span K
      (Basis.piTensorProduct (fun _ : Fin n => b₂) '' (key' ⁻¹' {k})) := fun k => by
    rw [labelledSpan_eq_span_image b₂ lab h₂, hfib]
  choose Θ hΘ using fun k : Set.range (fun f : Fin n → β => key (lab ∘ f)) =>
    show ∃ Θ : labelledSpan Q₂ (fun r => key r = k.1) ≃ₗ[K]
        labelledSpan Q₁ (fun r => key r = k.1),
      ∀ j x, ∃ hx : p₂ j x.1 ∈ labelledSpan Q₂ (fun r => key r = k.1),
        (Θ ⟨p₂ j x.1, hx⟩ : ⨂[K] _ : Fin n, W₁) = p₁ j (Θ x) from by
      obtain ⟨_, f, rfl⟩ := k
      exact h f
  exact exists_linearEquiv_of_fibres _ _ key' s₁ s₂ Θ hΘ

/-- A linear map of the factors carries a part onto the part of the images, for labels renamed. -/
theorem map_labelledSpan {R' : Type*} (ι : W₁ →ₗ[K] W₂) (g : R → R') {Q : R → Submodule K W₁}
    {Q' : R' → Submodule K W₂} (hQ : ∀ r, Q' (g r) = (Q r).map ι) {n : ℕ}
    {P : (Fin n → R) → Prop} {P' : (Fin n → R') → Prop}
    (hP : ∀ r', P' r' ↔ ∃ r, P r ∧ g ∘ r = r') :
    (labelledSpan Q P).map (PiTensorProduct.map fun _ : Fin n => ι) = labelledSpan Q' P' := by
  rw [labelledSpan, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨r, u, hr, hu, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, PiTensorProduct.map_tprod]
    exact tprod_mem_labelledSpan ((hP _).2 ⟨r, hr, rfl⟩) fun j => by
      rw [Function.comp_apply, hQ]; exact Submodule.mem_map_of_mem (hu j)
  · rintro _ ⟨r', u, hr', hu, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (hP r').1 hr'
    simp only [Function.comp_apply, hQ, Submodule.mem_map] at hu
    choose v hv hvu using hu
    refine Submodule.subset_span ⟨_, ⟨r, v, hr, hv, rfl⟩, ?_⟩
    rw [PiTensorProduct.map_tprod]
    exact congrArg _ (funext hvu)

end Glue

end Canon
