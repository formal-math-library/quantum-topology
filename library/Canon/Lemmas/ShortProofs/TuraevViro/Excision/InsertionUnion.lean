/-
An insertion after the union of two surfaces, on the images of the cylinders.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.RangeUnion
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.IteratedBands
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure

/-!
# An insertion of the states of two surfaces

When `U` is the disjoint union of two surfaces and an insertion leads from `U` to `T`, states of
the two surfaces in the images of the operators of the cylinders give one of `T`, bilinearly and
naturally in the colours of all discs; over all colours of the joined discs this is bijective.

## Main definitions

* `TuraevViro.Excision.IsInsertion.union`: the bilinear map of the images.

## Main results

* `TuraevViro.Excision.IsInsertion.union_natural`: naturality in the colours.
* `TuraevViro.Excision.IsInsertion.bijective_sum_union`: **all colours of the joined discs.**
-/

universe s w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
open ShortProofs.TuraevViro (IsDisjointUnion)
open ShortProofs.TuraevViroExtended
open scoped TensorProduct DirectSum

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Sums

variable {k : Type w} [Field k] {I : Type s} [Fintype I] [DecidableEq I] {M : I → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {N : Type*} [AddCommGroup N] [Module k N]

/-- A bijection on families in submodules, read on the direct sum of these submodules. -/
theorem bijective_toModule_of_bijOn (p : ∀ i, Submodule k (M i)) (q : Submodule k N)
    (φ : ∀ i, M i →ₗ[k] N) (ψ : ∀ i, p i →ₗ[k] q) (hψ : ∀ i x, (ψ i x : N) = φ i x.1)
    (h : Set.BijOn (fun f : ∀ i, M i => ∑ i, φ i (f i)) {f | ∀ i, f i ∈ p i} q) :
    Function.Bijective (DirectSum.toModule k I q ψ) := by
  let e := DirectSum.linearEquivFunOnFintype k I fun i => p i
  have he : ∀ x, ((DirectSum.toModule k I q ψ (e.symm x) : q) : N) =
      ∑ i, φ i (x i).1 := fun x => by
    have : e.symm x = ∑ i, DirectSum.lof k I (fun i => p i) i (x i) := e.injective (by
      rw [e.apply_symm_apply, map_sum]
      funext j
      simp [e, DirectSum.linearEquivFunOnFintype_lof])
    rw [this, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [DirectSum.toModule_lof, hψ]
  refine ⟨fun x y hxy => e.injective (funext fun i => Subtype.ext ?_), fun z => ?_⟩
  · have := h.injOn (x₁ := fun i => (e x i).1) (x₂ := fun i => (e y i).1)
      (fun i => (e x i).2) (fun i => (e y i).2)
      ((he (e x)).symm.trans (Eq.trans (by rw [e.symm_apply_apply, e.symm_apply_apply, hxy])
        (he (e y))))
    exact congrFun this i
  · obtain ⟨f, hf, hfz⟩ := h.surjOn z.2
    exact ⟨e.symm fun i => ⟨f i, hf i⟩, Subtype.ext ((he _).trans hfz)⟩

/-- A bijection from a direct sum after isomorphisms of the summands. -/
theorem bijective_toModule_comp_equiv {I' : Type*} [DecidableEq I'] {A B : I' → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module k (B i)] {ψ : ∀ i, B i →ₗ[k] N} {φ : ∀ i, A i →ₗ[k] N}
    (hψ : Function.Bijective (DirectSum.toModule k I' N ψ)) (e : ∀ i, A i ≃ₗ[k] B i)
    (h : ∀ i, φ i = ψ i ∘ₗ (e i).toLinearMap) :
    Function.Bijective (DirectSum.toModule k I' N φ) := by
  have key : DirectSum.toModule k I' N φ =
      DirectSum.toModule k I' N ψ ∘ₗ (DFinsupp.mapRange.linearEquiv e).toLinearMap := by
    refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun a => ?_
    refine (DirectSum.toModule_lof k i a).trans ((LinearMap.congr_fun (h i) a).trans ?_)
    refine Eq.trans ?_ (congrArg (DirectSum.toModule k I' N ψ) (DFinsupp.mapRange_single
      (f := fun i => e i) (hf := fun i => map_zero (e i)) (i := i) (b := a))).symm
    exact (DirectSum.toModule_lof (M := B) k i (e i a)).symm
  rw [key]
  exact hψ.comp (DFinsupp.mapRange.linearEquiv e).bijective

end Sums

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n₀ n n₁ n₂ : ℕ} {ι₀ ι ι₁ ι₂ : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁}
  {S₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n₀} {i₂ : Fin n₂ → Fin n₀} {j₁ : ι₁ → ι₀}
  {j₂ : ι₂ → ι₀}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {Q : Type} {A B : Q → ι₀} {j : ι → ι₀}
  {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) →
    (U.space k Y →ₗ[k] T.space k (Y ∘ j))}
  (h : IsInsertion.{s} k r U T A B j ins) (hU : IsDisjointUnion U S₁ S₂ i₁ i₂ j₁ j₂)

include h in
/-- An insertion maps the image of the operator of the cylinder to that image. -/
theorem IsInsertion.map_mem_range (Y : ι₀ → Center C) (π) {x : U.space k Y}
    (hx : x ∈ LinearMap.range (U.projector k Y r)) :
    ins Y π x ∈ LinearMap.range (T.projector k (Y ∘ j) r) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, LinearMap.congr_fun (h.projector_comp Y π) y⟩

/-- States of the two surfaces in the images as one state of the joined surface. -/
def IsInsertion.union (Y : ι₀ → Center C) (π : ∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) :
    LinearMap.range (S₁.projector k (Y ∘ j₁) r) →ₗ[k]
      LinearMap.range (S₂.projector k (Y ∘ j₂) r) →ₗ[k]
        LinearMap.range (T.projector k (Y ∘ j) r) :=
  (TensorProduct.mk k _ _).compr₂ ((ins Y π).restrict (fun _ hx => h.map_mem_range k r Y π hx) ∘ₗ
    (hU.rangeUnion k Y r).toLinearMap)

/-- The value of the bilinear map. -/
theorem IsInsertion.coe_union (Y : ι₀ → Center C) (π) (a b) :
    (h.union k r hU Y π a b : T.space k (Y ∘ j)) =
      ins Y π (hU.spaceUnion k Y (a.1 ⊗ₜ b.1)) :=
  rfl

/-- **Naturality:** morphisms of the colours of all discs that keep the pairings. -/
theorem IsInsertion.union_natural {Y Y' : ι₀ → Center C} (g : ∀ d, Y d ⟶ Y' d) (π π')
    (hπ : ∀ q, ((g (B q)).f ⊗ₘ (g (A q)).f) ≫ (π' q).f = (π q).f)
    (a : LinearMap.range (S₁.projector k (Y ∘ j₁) r))
    (b : LinearMap.range (S₂.projector k (Y ∘ j₂) r)) :
    T.colourMap k (fun c => g (j c)) (h.union k r hU Y π a b).1 =
      (h.union k r hU Y' π'
        ⟨S₁.colourMap k (fun c => g (j₁ c)) a.1, colourMap_mem_range_projector k S₁ r _ a.2⟩
        ⟨S₂.colourMap k (fun c => g (j₂ c)) b.1, colourMap_mem_range_projector k S₂ r _ b.2⟩).1 :=
  (LinearMap.congr_fun (h.natural g π π' hπ) _).trans
    (congrArg (ins Y' π') (LinearMap.congr_fun (hU.colourMap_union k Y g) (a.1 ⊗ₜ b.1)))

open Classical in
/-- **The sum over all colours of the joined discs is bijective.** -/
theorem IsInsertion.bijective_sum_union {I : Type s} [Finite I] [Fintype (Q → I)]
    (z₁ z₂ : I → Center C) (π : ∀ i, z₂ i ⊗ z₁ i ⟶ 𝟙_ (Center C))
    (hglue : ∀ A' B' : C, Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A' B'))
    (Y : (Q → I) → ι₀ → Center C) (Y' : ι → Center C) (ha : ∀ l q, Y l (A q) = z₁ (l q))
    (hb : ∀ l q, Y l (B q) = z₂ (l q)) (hY : ∀ l, Y l ∘ j = Y') :
    Function.Bijective (DirectSum.toModule k (Q → I) (LinearMap.range (T.projector k Y' r))
      fun l => (spaceCast k T (hY l)).restrict
          (fun _ hx => (bijOn_spaceCast k r T (hY l)).mapsTo hx) ∘ₗ
        TensorProduct.lift
          (h.union k r hU (Y l) fun q => castPairing (ha l q) (hb l q) (π (l q)))) := by
  let e := fun l => hU.rangeUnion k (Y l) r
  let ψ := fun l => (spaceCast k T (hY l)).restrict
      (fun _ hx => (bijOn_spaceCast k r T (hY l)).mapsTo hx) ∘ₗ
    (ins (Y l) fun q => castPairing (ha l q) (hb l q) (π (l q))).restrict
      (fun _ hx => h.map_mem_range k r (Y l) _ hx)
  have hψ := bijective_toModule_of_bijOn (fun l => LinearMap.range (U.projector k (Y l) r))
    (LinearMap.range (T.projector k Y' r)) (fun l => spaceCast k T (hY l) ∘ₗ
      ins (Y l) fun q => castPairing (ha l q) (hb l q) (π (l q))) ψ (fun _ _ => rfl)
    (h.bijOn z₁ z₂ π hglue Y Y' ha hb hY)
  exact bijective_toModule_comp_equiv hψ e fun l => TensorProduct.ext' fun _ _ => rfl

end TuraevViro.Excision
