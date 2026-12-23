import Canon.Lemmas.SatakeTheory.Existence.Exchange.OrderedOperations

/-!
# Categories over the operators in which an object is a tuple of objects

The homotopy category of a family of sheaves over the operators of the factorisation operad has
universal images, and the objects over a tuple of colours are the tuples of objects over its
colours.  This file records these properties and their consequences for tuples with two positions.

## Main definitions and results

* `SatakeTheory.HasTuples P`: the properties.
* `SatakeTheory.HasTuples.existsUnique_hom_pair`: arrows to an object over two positions.
* `SatakeTheory.HasTuples.isStronglyCocartesian_of_parts`: an arrow is universal when its parts are.
-/

universe w v₂ u₂

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳]

/-- Universal images exist, and the objects over a tuple of colours are the tuples of objects over
its colours. -/
structure HasTuples (P : 𝒳 ⥤ FactorisationOperad.{w}) : Prop where
  hasImages : HasImages P
  hasMembers : HasMembers P
  exists_tuple (Y : FactorisationOperad.{w}) (z : Fin Y.index.card → 𝒳)
    (hz : ∀ b, P.obj (z b) = single (Y.colour b)) :
    ∃ (y : 𝒳) (π : ∀ b, y ⟶ z b), P.obj y = Y ∧
      ∀ b, P.IsStronglyCocartesian (positionMap Y b) (π b)

section Factor

variable {P : 𝒳 ⥤ FactorisationOperad.{w}} {X Y Z : FactorisationOperad.{w}} {f : X ⟶ Y}
  {g : Y ⟶ Z} {f' : X ⟶ Z} {x y z : 𝒳} {φ : x ⟶ y}

/-- An arrow lifts an operation equal to one that it lifts. -/
theorem isHomLift_congr {h : X ⟶ Y} (hφ : P.IsHomLift f φ) (hfh : f = h) : P.IsHomLift h φ :=
  hfh ▸ hφ

/-- An arrow over a composite factors through a universal one. -/
theorem exists_fac (hφ : P.IsStronglyCocartesian f φ) {ψ : x ⟶ z} (hψ : P.IsHomLift f' ψ)
    (h : f' = f ≫ g) : ∃ χ : y ⟶ z, P.IsHomLift g χ ∧ φ ≫ χ = ψ :=
  (Functor.IsStronglyCocartesian.universal_property P f φ g f' h ψ).exists

/-- Factors through a universal arrow are unique. -/
theorem eq_of_fac (hφ : P.IsStronglyCocartesian f φ) {χ χ' : y ⟶ z} (hχ : P.IsHomLift g χ)
    (hχ' : P.IsHomLift g χ') (h : φ ≫ χ = φ ≫ χ') : χ = χ' :=
  Functor.IsStronglyCocartesian.ext P f φ g h

/-- The factor of a universal arrow through a universal arrow is universal. -/
theorem isStronglyCocartesian_of_fac (hφ : P.IsStronglyCocartesian f φ) {χ : y ⟶ z}
    (hχ : P.IsHomLift g χ) (hψ : P.IsStronglyCocartesian f' (φ ≫ χ)) (h : f' = f ≫ g) :
    P.IsStronglyCocartesian g χ := by
  subst h
  exact Functor.IsStronglyCocartesian.of_comp P (f := f) (φ := φ)

/-- Composites lift composites. -/
theorem isHomLift_comp (hφ : P.IsHomLift f φ) {χ : y ⟶ z} (hχ : P.IsHomLift g χ)
    (h : f' = f ≫ g) : P.IsHomLift f' (φ ≫ χ) :=
  h ▸ inferInstance

/-- Composites of universal arrows are universal. -/
theorem isStronglyCocartesian_comp (hφ : P.IsStronglyCocartesian f φ) {χ : y ⟶ z}
    (hχ : P.IsStronglyCocartesian g χ) (h : f' = f ≫ g) : P.IsStronglyCocartesian f' (φ ≫ χ) :=
  h ▸ inferInstance

end Factor

namespace HasTuples

variable {P : 𝒳 ⥤ FactorisationOperad.{w}} (hP : HasTuples P)
include hP

/-- An arrow to an object over two positions is the pair of its parts. -/
theorem existsUnique_hom_pair {X Y : FactorisationOperad.{w}} (f : X ⟶ Y)
    {b₀ b₁ : Fin Y.index.card} (hb : ∀ b, b = b₀ ∨ b = b₁) {x y z₀ z₁ : 𝒳} (π₀ : y ⟶ z₀)
    (π₁ : y ⟶ z₁) (hπ₀ : P.IsStronglyCocartesian (positionMap Y b₀) π₀)
    (hπ₁ : P.IsStronglyCocartesian (positionMap Y b₁) π₁) (g₀ : x ⟶ z₀) (g₁ : x ⟶ z₁)
    (hg₀ : P.IsHomLift (f ≫ positionMap Y b₀) g₀) (hg₁ : P.IsHomLift (f ≫ positionMap Y b₁) g₁)
    (hne : b₀ ≠ b₁) : ∃! h : x ⟶ y, P.IsHomLift f h ∧ h ≫ π₀ = g₀ ∧ h ≫ π₁ = g₁ := by
  have key : ∀ b, ∃ (z : 𝒳) (π : y ⟶ z) (g : x ⟶ z), P.IsStronglyCocartesian (positionMap Y b) π ∧
      P.IsHomLift (f ≫ positionMap Y b) g ∧
        ((b = b₀ ∧ ∀ h : x ⟶ y, h ≫ π = g ↔ h ≫ π₀ = g₀) ∨
          b = b₁ ∧ ∀ h : x ⟶ y, h ≫ π = g ↔ h ≫ π₁ = g₁) := by
    intro b
    rcases hb b with rfl | rfl
    · exact ⟨z₀, π₀, g₀, hπ₀, hg₀, Or.inl ⟨rfl, fun _ => Iff.rfl⟩⟩
    · exact ⟨z₁, π₁, g₁, hπ₁, hg₁, Or.inr ⟨rfl, fun _ => Iff.rfl⟩⟩
  choose z π g hπ hg h using key
  have hiff : ∀ k : x ⟶ y, (∀ b, k ≫ π b = g b) ↔ k ≫ π₀ = g₀ ∧ k ≫ π₁ = g₁ := by
    refine fun k => ⟨fun hk => ⟨?_, ?_⟩, fun hk b => ?_⟩
    · exact ((h b₀).resolve_right fun h => hne h.1).2 k |>.1 (hk b₀)
    · exact ((h b₁).resolve_left fun h => hne h.1.symm).2 k |>.1 (hk b₁)
    · exact (h b).elim (fun h => (h.2 k).2 hk.1) fun h => (h.2 k).2 hk.2
  simpa only [hiff] using hP.hasMembers f (IsHomLift.domain_eq P (f ≫ positionMap Y b₀) g₀)
    (IsHomLift.domain_eq P (positionMap Y b₀) π₀) π hπ g hg

/-- Arrows to an object over two positions are equal when their parts are. -/
theorem hom_ext_pair {Y : FactorisationOperad.{w}} {b₀ b₁ : Fin Y.index.card}
    (hb : ∀ b, b = b₀ ∨ b = b₁) (hne : b₀ ≠ b₁) {x y z₀ z₁ : 𝒳} {π₀ : y ⟶ z₀} {π₁ : y ⟶ z₁}
    (hπ₀ : P.IsStronglyCocartesian (positionMap Y b₀) π₀)
    (hπ₁ : P.IsStronglyCocartesian (positionMap Y b₁) π₁) {g h : x ⟶ y}
    (h₀ : g ≫ π₀ = h ≫ π₀) (h₁ : g ≫ π₁ = h ≫ π₁) : g = h := by
  have e : P.obj y = Y := IsHomLift.domain_eq P (positionMap Y b₀) π₀
  have key : ∀ {z : 𝒳} {b : Fin Y.index.card} {π : y ⟶ z} (_ : g ≫ π = h ≫ π)
      (_ : P.IsHomLift (positionMap Y b) π),
      (P.map g ≫ eqToHom e) ≫ positionMap Y b = (P.map h ≫ eqToHom e) ≫ positionMap Y b := by
    intro z b π hπ hb
    have : P.IsHomLift ((P.map h ≫ eqToHom e) ≫ positionMap Y b) (g ≫ π) := hπ ▸ inferInstance
    exact (IsHomLift.fac P ((P.map g ≫ eqToHom e) ≫ positionMap Y b) (g ≫ π)).trans
      (IsHomLift.fac P ((P.map h ≫ eqToHom e) ≫ positionMap Y b) (g ≫ π)).symm
  have hf : P.map g ≫ eqToHom e = P.map h ≫ eqToHom e := by
    refine hom_ext_positionMap fun b => ?_
    rcases hb b with rfl | rfl
    · exact key h₀ inferInstance
    · exact key h₁ inferInstance
  exact (hP.existsUnique_hom_pair (P.map g ≫ eqToHom e) hb π₀ π₁ hπ₀ hπ₁ (g ≫ π₀) (g ≫ π₁)
    inferInstance inferInstance hne).unique ⟨inferInstance, rfl, rfl⟩
      ⟨hf ▸ inferInstance, h₀.symm, h₁.symm⟩

/-- **An arrow to an object over two positions is universal when its parts are.** -/
theorem isStronglyCocartesian_of_parts {X Y : FactorisationOperad.{w}} (f : X ⟶ Y)
    {b₀ b₁ : Fin Y.index.card} (hb : ∀ b, b = b₀ ∨ b = b₁) (hne : b₀ ≠ b₁) {x y z₀ z₁ : 𝒳}
    (π₀ : y ⟶ z₀) (π₁ : y ⟶ z₁) (hπ₀ : P.IsStronglyCocartesian (positionMap Y b₀) π₀)
    (hπ₁ : P.IsStronglyCocartesian (positionMap Y b₁) π₁) (φ : x ⟶ y) (hφ : P.IsHomLift f φ)
    (h₀ : P.IsStronglyCocartesian (f ≫ positionMap Y b₀) (φ ≫ π₀))
    (h₁ : P.IsStronglyCocartesian (f ≫ positionMap Y b₁) (φ ≫ π₁)) :
    P.IsStronglyCocartesian f φ := by
  obtain ⟨y', ψ, hψ⟩ := hP.hasImages f x (IsHomLift.domain_eq P f φ)
  let i := Functor.IsStronglyCocartesian.map P f ψ (Category.comp_id f).symm φ
  have hi : ψ ≫ i = φ := Functor.IsStronglyCocartesian.fac P f ψ _ φ
  have hiid : P.IsHomLift (𝟙 Y) i := Functor.IsStronglyCocartesian.map_isHomLift P f ψ _ φ
  have h₀' : P.IsStronglyCocartesian (positionMap Y b₀) (i ≫ π₀) := by
    have : P.IsStronglyCocartesian (f ≫ positionMap Y b₀) (ψ ≫ i ≫ π₀) := by
      rwa [← Category.assoc, hi]
    exact Functor.IsStronglyCocartesian.of_comp P (f := f) (φ := ψ)
  have h₁' : P.IsStronglyCocartesian (positionMap Y b₁) (i ≫ π₁) := by
    have : P.IsStronglyCocartesian (f ≫ positionMap Y b₁) (ψ ≫ i ≫ π₁) := by
      rwa [← Category.assoc, hi]
    exact Functor.IsStronglyCocartesian.of_comp P (f := f) (φ := ψ)
  obtain ⟨j, ⟨hj, hj₀, hj₁⟩, -⟩ := hP.existsUnique_hom_pair (𝟙 Y) hb (i ≫ π₀) (i ≫ π₁) h₀' h₁'
    π₀ π₁ inferInstance inferInstance hne
  have e₁ : j ≫ i = 𝟙 y := hP.hom_ext_pair hb hne hπ₀ hπ₁ (by simpa using hj₀) (by simpa using hj₁)
  have e₂ : i ≫ j = 𝟙 y' := hP.hom_ext_pair hb hne h₀' h₁' (by rw [Category.assoc, hj₀]; simp)
    (by rw [Category.assoc, hj₁]; simp)
  have : IsIso i := ⟨j, e₂, e₁⟩
  have h : P.IsStronglyCocartesian (f ≫ 𝟙 Y) (ψ ≫ i) := inferInstance
  rwa [hi, Category.comp_id] at h

/-- Two arrows have one composite with an arrow over a composite operation, when they have one
composite with each part of its first factor. -/
theorem comp_eq_of_parts {Y Y' Z : FactorisationOperad.{w}} {s : Y ⟶ Y'} {g : Y' ⟶ Z}
    {b₀ b₁ : Fin Y'.index.card} (hb : ∀ b, b = b₀ ∨ b = b₁) (hne : b₀ ≠ b₁) {x y z₀ z₁ z : 𝒳}
    {ψ₀ : y ⟶ z₀} {ψ₁ : y ⟶ z₁} {ω : y ⟶ z}
    (h₀ : P.IsStronglyCocartesian (s ≫ positionMap Y' b₀) ψ₀)
    (h₁ : P.IsStronglyCocartesian (s ≫ positionMap Y' b₁) ψ₁) (hω : P.IsHomLift (s ≫ g) ω)
    {φ φ' : x ⟶ y} (e₀ : φ ≫ ψ₀ = φ' ≫ ψ₀) (e₁ : φ ≫ ψ₁ = φ' ≫ ψ₁) : φ ≫ ω = φ' ≫ ω := by
  obtain ⟨y', σ, hσ⟩ := hP.hasImages s y (IsHomLift.domain_eq P (s ≫ g) ω)
  obtain ⟨π₀, hπ₀, rfl⟩ := exists_fac hσ h₀.toIsHomLift rfl
  obtain ⟨π₁, hπ₁, rfl⟩ := exists_fac hσ h₁.toIsHomLift rfl
  obtain ⟨χ, -, rfl⟩ := exists_fac hσ hω rfl
  have : φ ≫ σ = φ' ≫ σ := hP.hom_ext_pair hb hne (isStronglyCocartesian_of_fac hσ hπ₀ h₀ rfl)
    (isStronglyCocartesian_of_fac hσ hπ₁ h₁ rfl) (by simpa using e₀) (by simpa using e₁)
  rw [reassoc_of% this]

end HasTuples

end SatakeTheory
