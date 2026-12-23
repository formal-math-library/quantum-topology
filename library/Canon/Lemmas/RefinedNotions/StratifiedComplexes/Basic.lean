import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.EtaleRestriction

/-!
# Stratified constructible sheaves: isomorphisms and zero

## Main results

* `RefinedNotions.StratifiedComplexes.nonempty_iso_of_isEtaleInverseImage`: the inverse image of an
  étale sheaf is unique up to isomorphism.
* `RefinedNotions.StratifiedComplexes.isConstructible_of_iso`
* `RefinedNotions.StratifiedComplexes.isConstructible_of_isZero`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ZeroObject

namespace RefinedNotions.StratifiedComplexes

/-- Universal arrows are unique up to isomorphism. -/
theorem nonempty_iso_of_universal {A B : Type*} [Category A] [Category B] (P : A ⥤ B) {F : B}
    {G G' : A} (η : F ⟶ P.obj G) (η' : F ⟶ P.obj G')
    (h : ∀ H, Function.Bijective fun g : G ⟶ H => η ≫ P.map g)
    (h' : ∀ H, Function.Bijective fun g : G' ⟶ H => η' ≫ P.map g) : Nonempty (G ≅ G') := by
  obtain ⟨a, ha⟩ := (h G').2 η'
  obtain ⟨b, hb⟩ := (h' G).2 η
  dsimp only at ha hb
  exact ⟨⟨a, b, (h G).1 (by simp [reassoc_of% ha, hb]), (h' G').1 (by simp [reassoc_of% hb, ha])⟩⟩

/-- Iterated extensions may be replaced by isomorphic objects. -/
theorem isIteratedExtension_of_iso {C : Type*} [Category C] [Abelian C] {P : ObjectProperty C}
    {A B : C} (e : A ≅ B) (h : P.IsIteratedExtension A) : P.IsIteratedExtension B := by
  induction h with
  | zero hA => exact .zero (hA.of_iso e.symm)
  | extension S hS h₁ h₃ =>
    let T : ShortComplex C := .mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp)
    exact .extension T (ShortComplex.shortExact_of_iso (S₁ := S) (S₂ := T)
      (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp [T]) (by simp [T])) hS) h₁ h₃

variable {R : Type u} [CommRing R] {X Z S : Scheme.{u}} {s : X ⟶ S}

set_option backward.isDefEq.respectTransparency.types false in
/-- Isomorphic sheaves have the same inverse images. -/
theorem isEtaleInverseImage_of_iso {i : Z ⟶ X}
    {F F' : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    {G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} R)} {η} (e : F' ≅ F)
    (h : Scheme.IsEtaleInverseImage i F G η) :
    Scheme.IsEtaleInverseImage i F' G (e.hom.hom ≫ η) := fun H => by
  have : (fun g : G ⟶ H => (e.hom.hom ≫ η) ≫ Functor.whiskerLeft _ g.hom) =
      (fun x => e.hom.hom ≫ x) ∘ fun g : G ⟶ H => η ≫ Functor.whiskerLeft _ g.hom :=
    funext fun g => Category.assoc _ _ _
  rw [this]
  have he : IsIso e.hom.hom := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map e.hom))
  exact .comp ⟨fun a b hab => (cancel_epi e.hom.hom).1 hab, fun b => ⟨inv e.hom.hom ≫ b, by simp⟩⟩
    (h H)

set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse image of an étale sheaf is unique up to isomorphism. -/
theorem nonempty_iso_of_isEtaleInverseImage {i : Z ⟶ X}
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    {G G' : Sheaf Z.smallEtaleTopology (ModuleCat.{u} R)} {η η'}
    (h : Scheme.IsEtaleInverseImage i F G η) (h' : Scheme.IsEtaleInverseImage i F G' η') :
    Nonempty (G ≅ G') :=
  nonempty_iso_of_universal (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj
    (MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{u}) ⊤ i).op) η η' h h'

/-- Local constancy passes to isomorphic sheaves. -/
theorem isLocallyConstantFinite_of_iso {F F' : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    (e : F' ≅ F) (h : F.IsLocallyConstantFinite) : F'.IsLocallyConstantFinite := fun U =>
  let ⟨A, hA, hc⟩ := h U
  ⟨A, hA, fun V f hf => let ⟨M, hM, ⟨a⟩⟩ := hc f hf
    ⟨M, hM, ⟨(X.smallEtaleTopology.overPullback (ModuleCat.{u} R) V).mapIso e ≪≫ a⟩⟩⟩

/-- The zero sheaf is locally constant. -/
theorem isLocallyConstantFinite_of_isZero {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    (h : IsZero F) : F.IsLocallyConstantFinite := fun U =>
  ⟨⊤, X.smallEtaleTopology.top_mem U, fun V _ _ => ⟨.of R PUnit, inferInstance,
    ⟨(X.smallEtaleTopology.overPullback (ModuleCat.{u} R) V).mapIso (h.iso
      ((constantSheaf _ _).map_isZero (ModuleCat.isZero_of_subsingleton _)))⟩⟩⟩

/-- `(T, L)`-constructibility passes to isomorphic sheaves. -/
theorem isConstructible_of_iso {T : Scheme.EtaleConstructibilityPair R s}
    {F F' : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (e : F' ≅ F) (h : T.IsConstructible F) :
    T.IsConstructible F' := fun t =>
  let ⟨G, _, hη, hG⟩ := h t
  ⟨G, _, isEtaleInverseImage_of_iso e hη, hG⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The zero sheaf is `(T, L)`-constructible. -/
theorem isConstructible_of_isZero (T : Scheme.EtaleConstructibilityPair R s)
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (h : IsZero F) : T.IsConstructible F :=
  fun t => ⟨0, 0, fun H => by
    have hF : IsZero F.obj := (sheafToPresheaf _ _).map_isZero h
    exact ⟨fun a b _ => (isZero_zero _).eq_of_src a b, fun b => ⟨0, hF.eq_of_src _ _⟩⟩,
    isLocallyConstantFinite_of_isZero (isZero_zero _), .zero (isZero_zero _)⟩

end RefinedNotions.StratifiedComplexes
