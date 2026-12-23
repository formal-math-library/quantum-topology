import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ColourWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductColours

/-!
# Colours from colours at one point

Let `σ` be a family over `T` of local systems with values in `B` on a smooth projective curve.  The
colours of a product `v * w` are built from products of compact colours with one label, one for each
value of `v`, with the compact colours of `w`.

## Main results

* `SatakeTheory.MainEquivalence.IsColour.prop_of_compact`: colours from those of compact crystals.
* `SatakeTheory.MainEquivalence.IsColour.prop_of_oneLabel`: colours from colours with one label.
* `SatakeTheory.MainEquivalence.IsColour.prop_of_points`: the theorem.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.Tori Simplicial _root_.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open Triangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {T B : Prestack k}

/-- Products of sheaves are commutative. -/
theorem nonempty_tensorClass_comm (a b : (QCoh T : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ((tensorClass (sheafClass a)).obj (hoObj b) ≅
      (tensorClass (sheafClass b)).obj (hoObj a)) := by
  obtain ⟨c, hc⟩ := exists_sheafClass_eq (sheafClass b * sheafClass a)
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso hc
  obtain ⟨j⟩ := Tori.nonempty_tensorClass_obj_iso (hc.trans (mul_comm _ _))
  exact ⟨i ≪≫ j.symm⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {σ : prod T (schemeDeRham X) ⟶ B}

/-- A localizing subcategory contains all colours if it contains those of compact crystals. -/
theorem IsColour.prop_of_compact {ι : Type u} [Fintype ι] [Nonempty ι] {v : ι → SheafClasses B}
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))}
    {E : StableHomotopy (isStableCategory_qcoh T)} (h : IsColour σ v N E)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒢.IsLocalizing.{u}]
    (h𝒢 : ∀ (N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))) E,
      CompactThick.factorsFiniteSums.{u} _ N → IsColour σ v N E → 𝒢 E) : 𝒢 E := by
  have := quasicategory_dgAlgebra k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (tuplesDeRham X ι)) (isCocomplete_qcoh _)
  obtain ⟨_, G, hG, hN⟩ := exists_localizingClosure (hasCompactGenerators_tuplesDeRham (X := X)
    (isCoCartesianFamily_moduleFamilyProj k) ι).of_colours
  obtain ⟨F, hF, hF'⟩ := exists_colourFunctor σ v
  have key : 𝒢 (F.obj N) := hN N (𝒢.inverseImage F) (hF' 𝒢)
    fun _ ⟨i, hi⟩ => hi ▸ h𝒢 _ _ (hG i) (hF _)
  obtain ⟨_, h₁⟩ := hF N
  obtain ⟨_, h₂⟩ := h
  obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) h₁ h₂
  exact 𝒢.prop_of_iso i key

/-- **Colours from colours with one label**: a localizing subcategory contains the colours of `v` if
it contains the products of compact colours with one label, one for each value of `v`. -/
theorem IsColour.prop_of_oneLabel {P : SheafClasses B → SheafClasses T → Prop}
    (hP : ∀ c (N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))) E,
      CompactThick.factorsFiniteSums.{u} _ N → IsColour σ (fun _ : Labels.{u} 0 => c) N (hoObj E) →
        P c (sheafClass E)) {m : ℕ} {v : Labels.{u} m → SheafClasses B}
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
    {E : StableHomotopy (isStableCategory_qcoh T)} (h : IsColour σ v N E)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒢.IsLocalizing.{u}]
    (h𝒢 : ∀ c : Labels.{u} m → SheafClasses T, (∀ i, P (v i) (c i)) →
      ∀ M, sheafClass M = ∏ i, c i → 𝒢 (hoObj M)) : 𝒢 E := by
  induction m generalizing E 𝒢 with
  | zero =>
    have : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
    refine h.prop_of_compact 𝒢 fun N E hN hE => h𝒢 (fun _ => sheafClass E.as.as) (fun i => ?_)
      E.as.as (Fintype.prod_unique fun _ => sheafClass E.as.as).symm
    refine hP _ N _ hN ?_
    rwa [show (fun _ => v i) = v from funext fun j => congrArg v (Subsingleton.elim _ _)]
  | succ m ih =>
    let φ (i : Labels.{u} m) : Labels.{u} (m + 1) := ⟨i.down.castSucc⟩
    let ψ (_ : Labels.{u} 0) : Labels.{u} (m + 1) := ⟨Fin.last _⟩
    have hB : Function.Bijective (Sum.elim φ ψ) := by
      refine ⟨?_, fun ⟨j⟩ => ?_⟩
      · rintro (i | i) (j | j) h
        · exact congrArg _ (ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down h)))
        · exact ((Fin.castSucc_lt_last i.down).ne (congrArg ULift.down h)).elim
        · exact ((Fin.castSucc_lt_last j.down).ne' (congrArg ULift.down h)).elim
        · exact congrArg _ (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))
      · exact j.lastCases ⟨Sum.inr ⟨0⟩, rfl⟩ fun i => ⟨Sum.inl ⟨i⟩, rfl⟩
    let e := Equiv.ofBijective _ hB
    obtain ⟨F, hF, hF'⟩ := exists_colourFunctor σ v
    have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    have := hF' 𝒢
    have key : 𝒢 (F.obj N) := localizingClosure_exteriorProducts_tuplesDeRham hB N
      (𝒢.inverseImage F) ‹_› fun M ⟨N₁, N₂, _, _, hM⟩ => by
        obtain ⟨E₁, h₁⟩ := exists_isColour σ (v ∘ φ) N₁
        obtain ⟨E₂, h₂⟩ := exists_isColour σ (v ∘ ψ) N₂
        obtain ⟨_, h₃⟩ := IsColour.tensor hB (E₁ := E₁.as.as) (E₂ := E₂.as.as) h₁ h₂ hM
        obtain ⟨_, h₄⟩ := hF M
        obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) h₃ h₄
        refine 𝒢.prop_of_iso i ?_
        have : (𝒢.inverseImage (hoTensor (sheafClass E₁.as.as))).IsLocalizing.{u} :=
          isLocalizing_inverseImage_tensorClass 𝒢 _
        refine IsColour.prop_of_compact h₂ (𝒢.inverseImage (hoTensor (sheafClass E₁.as.as)))
          fun N₂ E₂ hN₂ h₂ => ?_
        have : (𝒢.inverseImage (hoTensor (sheafClass E₂.as.as))).IsLocalizing.{u} :=
          isLocalizing_inverseImage_tensorClass 𝒢 _
        obtain ⟨j⟩ := nonempty_tensorClass_comm E₂.as.as E₁.as.as
        refine 𝒢.prop_of_iso j (ih h₁ (𝒢.inverseImage (hoTensor (sheafClass E₂.as.as)))
          fun c hc M hM => ?_)
        obtain ⟨M', hM'⟩ := exists_sheafClass_eq (sheafClass M * sheafClass E₂.as.as)
        obtain ⟨j⟩ := Tori.nonempty_tensorClass_obj_iso hM'
        have hc' : ∀ i, P (v (e i)) (Sum.elim c (fun _ => sheafClass E₂.as.as) i) := by
          rintro (i | i)
          exacts [hc i, hP _ N₂ E₂.as.as hN₂ h₂]
        refine 𝒢.prop_of_iso j.symm (h𝒢 (Sum.elim c (fun _ => sheafClass E₂.as.as) ∘ e.symm)
          (fun i => by
            simpa only [e.apply_symm_apply, Function.comp_apply] using hc' (e.symm i)) M' ?_)
        rw [hM', hM, Function.comp_def, e.symm.prod_comp, Fintype.prod_sum_type]
        simp
    obtain ⟨_, h₁⟩ := hF N
    obtain ⟨_, h₂⟩ := h
    obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) h₁ h₂
    exact 𝒢.prop_of_iso i key

/-- **Colours at independent points generate**: a localizing subcategory contains the colours of
products `v i * w i` if it contains the products of compact colours of the `v i`, at one point each,
with the compact colours of `w`. -/
theorem IsColour.prop_of_points {m : ℕ} {v w : Labels.{u} m → SheafClasses B}
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
    {E : StableHomotopy (isStableCategory_qcoh T)} (h : IsColour σ (v * w) N E)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒢.IsLocalizing.{u}]
    (h𝒢 : ∀ (N₁ : Labels.{u} m → StableHomotopy (isStableCategory_qcoh
        (tuplesDeRham X (Labels.{u} 0)))) (E₁ : Labels.{u} m → (QCoh T : SSet.{u + 1}) _⦋0⦌)
      (N₂ : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))) E₂,
      (∀ i, Triangulated.CompactThick.factorsFiniteSums.{u} _ (N₁ i)) →
      (∀ i, IsColour σ (fun _ : Labels.{u} 0 => v i) (N₁ i) (hoObj (E₁ i))) →
      Triangulated.CompactThick.factorsFiniteSums.{u} _ N₂ → IsColour σ w N₂ E₂ →
        𝒢 ((hoTensor (∏ i, sheafClass (E₁ i))).obj E₂)) : 𝒢 E := by
  refine IsColour.prop_of_products h 𝒢 fun N₁ N₂ E₁ E₂ h₁ h₂ => ?_
  have : (𝒢.inverseImage (hoTensor (sheafClass E₁))).IsLocalizing.{u} :=
    isLocalizing_inverseImage_tensorClass 𝒢 _
  refine IsColour.prop_of_compact h₂ (𝒢.inverseImage (hoTensor (sheafClass E₁)))
    fun N₂ E₂ hN₂ h₂ => ?_
  have : (𝒢.inverseImage (hoTensor (sheafClass E₂.as.as))).IsLocalizing.{u} :=
    isLocalizing_inverseImage_tensorClass 𝒢 _
  obtain ⟨j⟩ := nonempty_tensorClass_comm E₂.as.as E₁
  refine 𝒢.prop_of_iso j (IsColour.prop_of_oneLabel (P := fun c d =>
    ∃ (N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))) (E : _),
      CompactThick.factorsFiniteSums.{u} _ N ∧
        IsColour σ (fun _ : Labels.{u} 0 => c) N (hoObj E) ∧ sheafClass E = d)
    (fun c N E hN hE => ⟨N, E, hN, hE, rfl⟩) h₁
    (𝒢.inverseImage (hoTensor (sheafClass E₂.as.as))) fun c hc M hM => ?_)
  choose N₁ E₁ hN₁ h₁ hE₁ using hc
  obtain ⟨j⟩ := nonempty_tensorClass_comm M E₂.as.as
  refine 𝒢.prop_of_iso j ?_
  rw [hM, ← funext hE₁]
  exact h𝒢 N₁ E₁ N₂ E₂ hN₁ h₁ hN₂ h₂

end SatakeTheory.MainEquivalence

end
