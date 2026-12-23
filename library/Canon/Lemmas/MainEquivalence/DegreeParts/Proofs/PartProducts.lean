import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DistinctValues
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.UniversalProducts
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportClasses

/-!
# Products of parts of the functions near distinct points

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights.  Functions of
given weights at finitely many distinct points multiply to the functions of these weights near the
points.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.exists_isDegreePart_prod`: products of parts are parts.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry InfinityCat
open Limits (Fan IsLimit)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- The components of an equivalence with a product may be exchanged. -/
theorem isPointwiseEquivalence_prodLift_swap {S Y D : Prestack k} {q : S ⟶ Y} {p : S ⟶ D}
    (h : IsPointwiseEquivalence (prod.lift q p)) : IsPointwiseEquivalence (prod.lift p q) := by
  have e : prod.lift q p ≫ (prodSwap Y D).hom = prod.lift p q := by
    refine prod.hom_ext ?_ ?_ <;> simp only [prodSwap, Category.assoc, prod.lift_fst, prod.lift_snd]
  exact e ▸ h.comp (isPointwiseEquivalence_of_isIso (prodSwap Y D).hom)

/-- The values of maps at one of finitely many distinct points. -/
theorem distinctSpreadMap_value (X : Over (Spec (CommRingCat.of k))) {Y Z : Prestack k} (f : Y ⟶ Z)
    {κ : Type u} (j : κ) : (distinctSpreadInclusion X Y κ ≫ entryValue X Y j) ≫ f =
      distinctSpreadMap X f κ ≫ distinctSpreadInclusion X Z κ ≫ entryValue X Z j := by
  rw [Category.assoc, ← spreadMap_entryValue, ← Category.assoc, ← Category.assoc,
    distinctSpreadMap_inclusion]

variable [CharZero k] {W' V T : Prestack k} {f : W' ⟶ prod V T} {κ : Type u} [Fintype κ]

/-- **Products of parts of the functions** at distinct points are parts of the functions near them.
-/
theorem exists_isDegreePart_prod (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    (ha : IsAffineMorphism (Hom.points f)) (hW' : IsDerivedStack W'.obj) (hV : IsDerivedStack V.obj)
    (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T) {L : Type*} {c : L → SheafClasses T}
    (hc : HasWeights T c) {l₀ : L} (h₀ : c l₀ = 1) (l : κ → (SheafClasses T)ˣ)
    {A : κ → qcohHo.obj (op (prod V T))}
    (hA : ∀ j, toSkeleton ((toSheafColours _).obj (A j)) ∈ dualisableClasses (prod V T))
    {w : ∀ j, (sheafPullback f).obj (A j) ⟶ Tori.unitSheaf W'}
    (hw : ∀ j, IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T) (l j)) (w j)) :
    ∃ (a : qcohHo.obj (op (distinctSpread X (prod V T) κ)))
      (u : (sheafPullback (distinctSpreadMap X f κ)).obj a ⟶ Tori.unitSheaf _),
      IsDegreePart (distinctSpreadMap X f κ) (distinctSpreadMap X (prod.fst V T) κ)
        (pullbackClass (distinctSpreadInclusion X (prod V T) κ)
          (spreadClass X fun j => pullbackClass (prod.snd V T) (l j))) u ∧
      familyClass u = ∏ j, pullFamilyClass (distinctSpreadMap_value X f j) (familyClass (w j)) := by
  obtain ⟨A₁, A₂, A₃, α, β, γ, h₁, h₂, h₃, g, q, hg, hq, h⟩ := exists_isUniversalPart_prod
    (fun j => IsDegreePart.isUniversalPart ha hT' hc h₀
      (Units.map (pullbackClass (prod.snd V T)) (l j)) (hw j)) hA
  let v (Y : Prestack k) (j : κ) := distinctSpreadInclusion X Y κ ≫ entryValue X Y j
  let t₁ : distinctSpread X W' κ ⟶ A₁ := h₁.lift (Fan.mk _ (v W'))
  let t₂ : distinctSpread X (prod V T) κ ⟶ A₂ := h₂.lift (Fan.mk _ (v (prod V T)))
  let t₃ : distinctSpread X V κ ⟶ A₃ := h₃.lift (Fan.mk _ (v V))
  have e₁ (j : κ) : t₁ ≫ α j = v W' j := h₁.fac _ ⟨j⟩
  have e₂ (j : κ) : t₂ ≫ β j = v (prod V T) j := h₂.fac _ ⟨j⟩
  have e₃ (j : κ) : t₃ ≫ γ j = v V j := h₃.fac _ ⟨j⟩
  have i₁ : IsPointwiseEquivalence (prod.lift (distinctSpreadProj X W' κ) t₁) :=
    isPointwiseEquivalence_prodLift_swap (isPointwiseEquivalence_distinctSpread hW' h₁)
  have i₂ : IsPointwiseEquivalence (prod.lift (distinctSpreadProj X (prod V T) κ) t₂) :=
    isPointwiseEquivalence_prodLift_swap (isPointwiseEquivalence_distinctSpread
      (LanglandsTheory.isDerivedStack_baseProd hV hT) h₂)
  have i₃ : IsPointwiseEquivalence (prod.lift (distinctSpreadProj X V κ) t₃) :=
    isPointwiseEquivalence_prodLift_swap (isPointwiseEquivalence_distinctSpread hV h₃)
  have sq : t₁ ≫ g = distinctSpreadMap X f κ ≫ t₂ := Fan.IsLimit.hom_ext h₂ _ _ fun j => by
    change (t₁ ≫ g) ≫ β j = (distinctSpreadMap X f κ ≫ t₂) ≫ β j
    rw [Category.assoc, ← hg, ← Category.assoc, e₁, Category.assoc (distinctSpreadMap X f κ), e₂]
    exact distinctSpreadMap_value X f j
  have sq' : t₂ ≫ q = distinctSpreadMap X (prod.fst V T) κ ≫ t₃ :=
    Fan.IsLimit.hom_ext h₃ _ _ fun j => by
      change (t₂ ≫ q) ≫ γ j = (distinctSpreadMap X (prod.fst V T) κ ≫ t₃) ≫ γ j
      rw [Category.assoc, ← hq, ← Category.assoc, e₂, Category.assoc (distinctSpreadMap X _ κ), e₃]
      exact distinctSpreadMap_value X (prod.fst V T) j
  obtain ⟨a, u, hu⟩ := exists_familyClass_eq
    (∏ j, pullFamilyClass (distinctSpreadMap_value X f j) (familyClass (w j)))
  refine ⟨a, u, ?_, hu⟩
  obtain ⟨_, _, _⟩ := isLeftAdjoint_full_faithful_of_hasWeightsAlong
    (hasWeightsAlong_distinctSpreadMap X hV hT hc κ) (l₀ := fun _ => l₀) (by simp [h₀, spreadClass])
  choose m hm using fun j => (hw j).exists_toSkeleton_eq
  have hℓ : IsUnit (pullbackClass (distinctSpreadInclusion X (prod V T) κ)
      (spreadClass X fun j => pullbackClass (prod.snd V T) ((l j : SheafClasses T)))) :=
    IsUnit.map _ (IsUnit.prod_iff.2 fun j _ => ((l j).isUnit.map _).map _)
  obtain ⟨ℓ, hℓ⟩ := hℓ
  rw [← hℓ]
  refine isDegreePart_of_isUniversalFor (m := ∏ j, pullbackClass (v V j) (m j)) ?_ fun n => ?_
  · have e := congrArg (FunctionClass.object _) hu
    rw [map_prod] at e
    refine e.trans ?_
    rw [hℓ, spreadClass, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    refine (object_pullFamilyClass _ _).trans ((congrArg (pullbackClass _) (hm j)).trans ?_)
    rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      distinctSpreadMap_value]
  · obtain ⟨n, rfl⟩ := (bijective_pullbackClass i₃).2 n
    have h' := h.isUniversalFor i₂ (t' := t₁) (f₀ := distinctSpreadMap X f κ)
      (by rw [distinctSpreadMap_proj]; exact i₁) sq n
    have E : distinctSpreadMap X (prod.fst V T) κ ≫ prod.lift (distinctSpreadProj X V κ) t₃ =
        prod.lift (distinctSpreadProj X (prod V T) κ) (t₂ ≫ q) := by
      rw [comp_prodLift, distinctSpreadMap_proj, sq']
    rw [hu, hℓ, spreadClass, map_prod, pullbackClass_pullbackClass, E]
    rw [map_prod, map_prod] at h'
    refine Eq.mp (congrArg₂ FunctionClass.IsUniversalFor (Finset.prod_congr rfl fun j _ =>
      pullFamilyClass_pullFamilyClass _ _ (e₂ j) (e₁ j) _ _)
        (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_))) h'
    rw [pullbackClass_pullbackClass, e₂, pullbackClass_pullbackClass]
    rfl

end MainEquivalence

end
