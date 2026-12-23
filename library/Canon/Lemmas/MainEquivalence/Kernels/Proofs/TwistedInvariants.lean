import Canon.Lemmas.MainEquivalence.Kernels.Proofs.EquivariantProducts

/-!
# Universal invariant arrows and invertible sheaves

Groups act on sheaves that have jointly universal invariant arrows to inverse images of a sheaf.
The products with an invertible sheaf from the base have such arrows to inverse images of the
product.

## Main results

* `SatakeTheory.MainEquivalence.IsUniversalInvariant.map_of_bijective`: equivalences.
* `SatakeTheory.MainEquivalence.IsUniversalInvariant.whiskerRight_of_isUnit`: invertible sheaves.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

namespace SatakeTheory.MainEquivalence

/-- **Equivalences keep jointly universal invariant arrows.** -/
theorem IsUniversalInvariant.map_of_bijective {B C I : Type*} [Category* B] [Category* C]
    {H : I → Type*} [∀ i, Group (H i)] {D D' : I → Type*} [∀ i, Category* (D i)]
    [∀ i, Category* (D' i)] {f : ∀ i, B ⥤ D i} {f' : ∀ i, C ⥤ D' i} {c : ∀ i, D i} {c' : ∀ i, D' i}
    {a : ∀ i, ArrowAction (f i) (c i) (H i)} {a' : ∀ i, ArrowAction (f' i) (c' i) (H i)} {P : B}
    {t : ∀ i, c i ⟶ (f i).obj P} (ht : IsUniversalInvariant a t) (F : B ⥤ C) [F.IsEquivalence]
    (ρ : ∀ i {X}, (c i ⟶ (f i).obj X) → (c' i ⟶ (f' i).obj (F.obj X)))
    (hρ : ∀ i X, Function.Bijective (ρ i (X := X)))
    (hF : ∀ i {X Y} (x : c i ⟶ (f i).obj X) (φ : X ⟶ Y),
      ρ i (x ≫ (f i).map φ) = ρ i x ≫ (f' i).map (F.map φ))
    (ha : ∀ i {X} (σ : H i) (x : c i ⟶ (f i).obj X), (a' i).act σ (ρ i x) = ρ i ((a i).act σ x)) :
    IsUniversalInvariant a' fun i => ρ i (t i) := by
  have hi (i) {X} (x : c i ⟶ (f i).obj X) :
      (a' i).IsInvariant (ρ i x) ↔ (a i).IsInvariant x :=
    forall_congr' fun σ => (ha i σ x).symm ▸ (hρ i X).1.eq_iff
  refine ⟨fun i => (hi i _).2 (ht.1 i), fun R x hx => ?_⟩
  let e := F.objObjPreimageIso R
  choose y hy using fun i => (hρ i _).2 (x i ≫ (f' i).map e.inv)
  have hx' (i) (φ : P ⟶ F.objPreimage R) :
      ρ i (t i) ≫ (f' i).map (F.map φ ≫ e.hom) = x i ↔ t i ≫ (f i).map φ = y i := by
    rw [← (hρ i _).1.eq_iff, hF, hy, Functor.map_comp, ← Category.assoc]
    exact ((Iso.eq_comp_inv ((f' i).mapIso e)).symm :)
  obtain ⟨φ, hφ, hφ'⟩ := ht.2 y fun i => (hi i _).1 (hy i ▸ (hx i).comp e.inv)
  refine ⟨F.map φ ≫ e.hom, fun i => (hx' i φ).2 (hφ i), fun ψ hψ => ?_⟩
  obtain ⟨ψ', hψ'⟩ := F.map_surjective (ψ ≫ e.inv)
  obtain rfl : ψ = F.map ψ' ≫ e.hom := by rw [hψ', Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [hφ' ψ' fun i => (hx' i ψ').1 (hψ i)]

variable {k : Type u} [Field k] [CharZero k] {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
  {V : Prestack k} {W : I → Prestack k} {s : ∀ i, H i → (W i ⟶ W i)}
  {hs : ∀ i σ τ, s i σ ≫ s i τ = s i (σ * τ)} {f : ∀ i, W i ⟶ V} (hf : ∀ i σ, s i σ ≫ f i = f i)
  {M : ∀ i, ActedSheaf (hs i)} {P : sheafColours V}
  {t : ∀ i, (M i).obj ⟶ (colourPullback (f i)).obj P}

/-- **Products with an invertible sheaf** from the base keep jointly universal invariant arrows. -/
theorem IsUniversalInvariant.whiskerRight_of_isUnit
    (ht : IsUniversalInvariant (fun i => (M i).toBase (hf i)) t) {E : sheafColours V}
    (hE : IsUnit (toSkeleton E)) :
    IsUniversalInvariant (fun i => ((M i).tensor (ActedSheaf.ofBase (hf i) E)).toBase (hf i))
      fun i => t i ▷ (colourPullback (f i)).obj E ≫ μ (colourPullback (f i)) P E := by
  have h {Y : Prestack k} {N : sheafColours Y} (hN : IsUnit (toSkeleton N)) :
      (tensorRight N).IsEquivalence := by
    obtain ⟨Y, ⟨e⟩, ⟨e'⟩⟩ := (isUnit_toSkeleton_iff _).1 hN
    exact tensorRight_isEquivalence_of_inverse e' e
  have := h hE
  have hE' (i) : (tensorRight ((colourPullback (f i)).obj E)).IsEquivalence := h (by
    rw [Tori.toSkeleton_colourPullback]
    exact hE.map _)
  refine ht.map_of_bijective (tensorRight E)
    (fun i X x => x ▷ (colourPullback (f i)).obj E ≫ μ (colourPullback (f i)) X E)
    (fun i X => ?_) (fun i X Y x φ => ?_) fun i X σ x => (M i).act_whiskerRight (hf i) E σ x
  · have := hE' i
    have h₁ : Function.Bijective fun x : (M i).obj ⟶ (colourPullback (f i)).obj X =>
      (tensorRight ((colourPullback (f i)).obj E)).map x :=
      ⟨Functor.map_injective _, Functor.map_surjective _⟩
    exact (Functor.Monoidal.μIso (colourPullback (f i)) X E).homToEquiv.bijective.comp h₁
  · simp

end SatakeTheory.MainEquivalence

end
