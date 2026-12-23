import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelComparison

/-!
# Coherence of comparisons of products

Comparisons respecting three instances of associativity respect the fourth of a pentagon, and
comparisons respecting symmetry and two instances of a hexagon respect the third.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definitions 1.2.1 and 1.2.24;
Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Cohen, Bundles,
Homotopy, and Manifolds, Definition 10.13; Hovey, Shipley, Smith, Symmetric spectra,
arXiv:math/9801077, Definition 1.1.1.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.LevelHom.Comparison

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {L L' : LevelData k m P}
  {hom : ∀ S : Fin m → Bool, CollageHom (L.collage S) (L'.collage S)}
  {T U V R TU UV TV VR TUV UVR W : Fin m → Bool}

/-- Two comparisons respect symmetry. -/
def RespectsSymm {s₁ : IsColourSum T U W} {s₂ : IsColourSum U T W} (e₁ : Comparison hom s₁)
    (e₂ : Comparison hom s₂) : Prop :=
  ∀ ⦃i j : P⦄ (h : i ≤ j) (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h),
    (e₁.iso h X Y).hom ≫ ((hom W).app i j h).map (L.σ s₁ s₂ h X Y).hom =
      (L'.σ s₁ s₂ h _ _).hom ≫ (e₂.iso h Y X).hom

theorem respectsSymm_symm {s₁ : IsColourSum T U W} (e : Comparison hom s₁)
    (s₂ : IsColourSum U T W) : RespectsSymm e (e.symm s₂) := fun i j h X Y => by
  simp only [symm, Iso.trans_hom, Functor.mapIso_hom]
  rw [reassoc_of% L'.σ_σ s₁ s₂]

theorem RespectsSymm.swap {s₁ : IsColourSum T U W} {s₂ : IsColourSum U T W}
    {e₁ : Comparison hom s₁} {e₂ : Comparison hom s₂} (he : RespectsSymm e₁ e₂) :
    RespectsSymm e₂ e₁ := fun i j h X Y => by
  rw [← cancel_epi (L'.σ s₁ s₂ h _ _).hom, reassoc_of% L'.σ_σ s₁ s₂,
    ← reassoc_of% (he h Y X), ← Functor.map_comp, L.σ_σ, CategoryTheory.Functor.map_id,
    Category.comp_id]

variable {a : IsColourSum T U TU} {b : IsColourSum TU V TUV} {c : IsColourSum TUV R W}
  {d : IsColourSum U V UV} {e : IsColourSum T UV TUV} {f : IsColourSum UV R UVR}
  {g : IsColourSum T UVR W} {p : IsColourSum V R VR} {q : IsColourSum U VR UVR}
  {r : IsColourSum TU VR W} {ea : Comparison hom a} {eb : Comparison hom b}
  {ec : Comparison hom c} {ed : Comparison hom d} {ee : Comparison hom e}
  {ef : Comparison hom f} {eg : Comparison hom g} {ep : Comparison hom p}
  {eq : Comparison hom q} {er : Comparison hom r}

/-- In a pentagon four respected instances of associativity give the fifth. -/
theorem respectsAssoc_of_pentagon (hb : ∀ i j h, IsExtensionBase k ((L.prod a).pairs i j h))
    (h₁ : RespectsAssoc ea eb ed ee) (h₂ : RespectsAssoc ee ec ef eg)
    (h₃ : RespectsAssoc ed ef ep eq) (h₄ : RespectsAssoc ea er eq eg) :
    RespectsAssoc eb ec ep er := by
  intro i j h X Z O
  refine (hb i j h).app_eq
    (((hom TU).rightExactLinear i j h).comp
      (((L'.prod b).rightExactLinear_right i j h (((hom V).app i j h).obj Z)).comp
        ((L'.prod c).rightExactLinear_right i j h (((hom R).app i j h).obj O))))
    (((L.prod r).rightExactLinear_right i j h (L.times p h Z O)).comp
      ((hom W).rightExactLinear i j h))
    (fun X => (L'.prod c).map h (eb.iso h X Z).hom (𝟙 _) ≫ (ec.iso h _ O).hom ≫
      ((hom W).app i j h).map (L.α b c p r h X Z O).hom)
    (fun X => (L'.α b c p r h _ _ _).hom ≫ (L'.prod r).map h (𝟙 _) (ep.iso h Z O).hom ≫
      (er.iso h X _).hom)
    (fun {X X₁} u => ?_) (fun {X X₁} u => ?_) (fun x => ?_) X
  · change (((L'.prod c).functor i j h).map
          (((L'.prod b).functor i j h).map (((hom TU).app i j h).map u) |>.app _)).app _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ ((hom W).app i j h).map ((((L.prod r).functor i j h).map u).app _)
    simp only [CollageProduct.map_app, Category.assoc, ← Functor.map_comp]
    rw [CollageProduct.map_comp_assoc, eb.iso_naturality_left, Category.id_comp,
      ← Category.comp_id (𝟙 (((hom R).app i j h).obj O)), ← CollageProduct.map_comp_assoc,
      reassoc_of% ec.iso_naturality_left, ← Functor.map_comp, L.α_naturality b c p r,
      CollageProduct.map_id, Category.id_comp]
  · change (((L'.prod c).functor i j h).map
          (((L'.prod b).functor i j h).map (((hom TU).app i j h).map u) |>.app _)).app _ ≫ _ =
        (_ ≫ _ ≫ _) ≫ ((hom W).app i j h).map ((((L.prod r).functor i j h).map u).app _)
    simp only [CollageProduct.map_app, Category.assoc]
    rw [reassoc_of% L'.α_naturality b c p r, CollageProduct.map_id, CollageProduct.map_comp_assoc,
      Category.comp_id, Category.id_comp, ← Category.id_comp (((hom TU).app i j h).map u),
      ← Category.comp_id (ep.iso h Z O).hom, ← CollageProduct.map_comp_assoc,
      er.iso_naturality_left, Category.comp_id]
  obtain ⟨X, Y⟩ := x
  change (L'.prod c).map h (eb.iso h (L.times a h X Y) Z).hom (𝟙 _) ≫ _ ≫
      ((hom W).app i j h).map (L.α b c p r h (L.times a h X Y) Z O).hom =
    (L'.α b c p r h _ _ _).hom ≫ _ ≫ (er.iso h (L.times a h X Y) _).hom
  let ζ := (L'.prod c).map h ((L'.prod b).map h (ea.iso h X Y).hom
    (𝟙 (((hom V).app i j h).obj Z))) (𝟙 (((hom R).app i j h).obj O))
  have : IsIso ζ := inferInstanceAs (IsIso (((L'.prod c).pairs i j h).map
    (Iso.prod (((L'.prod b).pairs i j h).mapIso (Iso.prod (ea.iso h X Y) (Iso.refl _)))
      (Iso.refl _)).hom))
  rw [← cancel_epi ζ, ← cancel_mono (((hom W).app i j h).map (L.α a r q g h X Y _).hom)]
  simp only [Category.assoc, ← Functor.map_comp, ζ]
  rw [← L.α_pentagon a b c d e f g p q r h X Y Z O, Functor.map_comp, Functor.map_comp,
    ← reassoc_of% ec.iso_naturality_left, CollageProduct.map_comp_assoc,
    CollageProduct.map_comp_assoc, Category.id_comp, Category.id_comp, Category.assoc, h₁ h X Y Z]
  have s₁ : (L'.prod c).map h ((L'.α a b d e h _ _ _).hom ≫
        (L'.prod e).map h (𝟙 (((hom T).app i j h).obj X)) (ed.iso h Y Z).hom ≫
          (ee.iso h X _).hom) (𝟙 (((hom R).app i j h).obj O)) =
      (L'.prod c).map h (L'.α a b d e h _ _ _).hom (𝟙 _) ≫
        (L'.prod c).map h ((L'.prod e).map h (𝟙 _) (ed.iso h Y Z).hom) (𝟙 _) ≫
          (L'.prod c).map h (ee.iso h X _).hom (𝟙 _) := by
    simp [CollageProduct.map_comp]
  rw [s₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₂ h X _ O, reassoc_of% L'.α_naturality e c f g,
    ← CategoryTheory.Functor.map_id ((hom T).app i j h), ← eg.iso_naturality,
    CategoryTheory.Functor.map_id]
  simp only [CollageProduct.map_comp_assoc, Category.comp_id]
  rw [h₃ h Y Z O]
  have s₂ : (L'.prod g).map h (𝟙 (((hom T).app i j h).obj X))
        ((L'.α d f p q h _ _ _).hom ≫ (L'.prod q).map h (𝟙 (((hom U).app i j h).obj Y))
          (ep.iso h Z O).hom ≫ (eq.iso h Y _).hom) =
      (L'.prod g).map h (𝟙 _) (L'.α d f p q h _ _ _).hom ≫
        (L'.prod g).map h (𝟙 _) ((L'.prod q).map h (𝟙 _) (ep.iso h Z O).hom) ≫
          (L'.prod g).map h (𝟙 _) (eq.iso h Y _).hom := by
    simp [CollageProduct.map_comp]
  rw [s₂]
  simp only [Category.assoc]
  rw [reassoc_of% L'.α_pentagon a b c d e f g p q r, reassoc_of% L'.α_naturality b c p r]
  refine congrArg (_ ≫ ·) ?_
  have s₃ : (L'.prod r).map h (ea.iso h X Y).hom
        ((L'.prod p).map h (𝟙 (((hom V).app i j h).obj Z)) (𝟙 (((hom R).app i j h).obj O))) ≫
      (L'.prod r).map h (𝟙 (((hom TU).app i j h).obj (L.times a h X Y))) (ep.iso h Z O).hom =
      (L'.prod r).map h (𝟙 _) (ep.iso h Z O).hom ≫
        (L'.prod r).map h (ea.iso h X Y).hom (𝟙 _) := by
    simp [CollageProduct.map_comp]
  refine Eq.trans ?_ ((reassoc_of% s₃) _).symm
  rw [h₄ h X Y _,
    ← CollageProduct.map_id (L'.prod a) h (((hom T).app i j h).obj X) (((hom U).app i j h).obj Y),
    reassoc_of% L'.α_naturality a r q g]


variable {s₁ : IsColourSum U T TU} {s₂ : IsColourSum T UV W} {s₃ : IsColourSum UV T W}
  {s₄ : IsColourSum T V TV} {s₅ : IsColourSum U TV W} {s₆ : IsColourSum V T TV}
  {t : IsColourSum TU V W} {et : Comparison hom t} {ef' : Comparison hom s₁}
  {e₂ : Comparison hom s₂} {e₃ : Comparison hom s₃} {eg' : Comparison hom s₄}
  {e₅ : Comparison hom s₅} {eq' : Comparison hom s₆}

/-- Stacked comparisons of products of three cells. -/
abbrev leftComparison (e₁ : Comparison hom a) (e₂ : Comparison hom t) {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h) :
    L'.times t h (L'.times a h (((hom T).app i j h).obj X) (((hom U).app i j h).obj Y))
        (((hom V).app i j h).obj Z) ⟶
      ((hom W).app i j h).obj (L.times t h (L.times a h X Y) Z) :=
  (L'.prod t).map h (e₁.iso h X Y).hom (𝟙 _) ≫ (e₂.iso h _ Z).hom

/-- Stacked comparisons of products of three cells, bracketed on the right. -/
abbrev rightComparison (e₃ : Comparison hom d) (e₄ : Comparison hom s₂) {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h) :
    L'.times s₂ h (((hom T).app i j h).obj X)
        (L'.times d h (((hom U).app i j h).obj Y) (((hom V).app i j h).obj Z)) ⟶
      ((hom W).app i j h).obj (L.times s₂ h X (L.times d h Y Z)) :=
  (L'.prod s₂).map h (𝟙 _) (e₃.iso h Y Z).hom ≫ (e₄.iso h X _).hom

theorem RespectsAssoc.commSq (h₁ : RespectsAssoc ea et ed e₂) {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h) :
    CommSq (L'.α a t d s₂ h _ _ _).hom (leftComparison ea et h X Y Z)
      (rightComparison ed e₂ h X Y Z)
      (((hom W).app i j h).map (L.α a t d s₂ h X Y Z).hom) :=
  ⟨((Category.assoc _ _ _).trans (h₁ h X Y Z)).symm⟩

/-- The hexagon with the instances of associativity between stacked comparisons. -/
theorem commSq_hexagon_symm (hσ : RespectsSymm e₂ e₃) {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h) :
    CommSq (L'.σ s₂ s₃ h _ _).hom (rightComparison ed e₂ h X Y Z)
      (leftComparison ed e₃ h Y Z X)
      (((hom W).app i j h).map (L.σ s₂ s₃ h X _).hom) :=
  ⟨by
    rw [Category.assoc, hσ h X _, reassoc_of% L'.σ_naturality s₂ s₃]⟩

theorem commSq_hexagon_left (hσ : RespectsSymm ea ef') {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h) :
    CommSq ((L'.prod t).map h (L'.σ a s₁ h (((hom T).app i j h).obj X)
        (((hom U).app i j h).obj Y)).hom (𝟙 (((hom V).app i j h).obj Z)))
      (leftComparison ea et h X Y Z) (leftComparison ef' et h Y X Z)
      (((hom W).app i j h).map ((L.prod t).map h (L.σ a s₁ h X Y).hom (𝟙 Z))) :=
  ⟨by
    rw [Category.assoc, ← et.iso_naturality_left]
    simp only [CollageProduct.map_comp_assoc]
    rw [hσ h X Y]⟩

theorem commSq_hexagon_right (hσ : RespectsSymm eg' eq') {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h) :
    CommSq ((L'.prod s₅).map h (𝟙 (((hom U).app i j h).obj Y))
        (L'.σ s₄ s₆ h (((hom T).app i j h).obj X) (((hom V).app i j h).obj Z)).hom)
      (rightComparison eg' e₅ h Y X Z) (rightComparison eq' e₅ h Y Z X)
      (((hom W).app i j h).map ((L.prod s₅).map h (𝟙 Y) (L.σ s₄ s₆ h X Z).hom)) :=
  ⟨by
    rw [Category.assoc, ← e₅.iso_naturality, CategoryTheory.Functor.map_id]
    simp only [CollageProduct.map_comp_assoc]
    rw [hσ h X Z]⟩

/-- In a hexagon two respected instances of associativity give the first. -/
theorem respectsAssoc_of_hexagon (σ₁ : RespectsSymm ea ef') (σ₂ : RespectsSymm e₂ e₃)
    (σ₃ : RespectsSymm eg' eq') (h₂ : RespectsAssoc ed e₃ eq' e₅)
    (h₃ : RespectsAssoc ef' et eg' e₅) : RespectsAssoc ea et ed e₂ := by
  intro i j h X Y Z
  have S := (((commSq_hexagon_left (et := et) σ₁ h X Y Z).horiz_comp
    ((h₃.commSq h Y X Z).horiz_comp (commSq_hexagon_right (e₅ := e₅) σ₃ h X Y Z)))).w
  simp only [← Functor.map_comp, ← L.σ_hexagon a t d s₂ s₃ s₁ s₄ s₅ s₆,
    ← L'.σ_hexagon a t d s₂ s₃ s₁ s₄ s₅ s₆] at S
  have S₂ := ((commSq_hexagon_symm (ed := ed) σ₂ h X Y Z).horiz_comp (h₂.commSq h Y Z X)).w
  simp only [← Functor.map_comp] at S₂
  rw [← Category.assoc, ← cancel_mono (((hom W).app i j h).map
      ((L.σ s₂ s₃ h X _).hom ≫ (L.α d s₃ s₆ s₅ h Y Z X).hom)), Category.assoc, ← Functor.map_comp]
  simp only [Category.assoc] at S S₂ ⊢
  rw [← S₂]
  exact S.symm

/-- In a hexagon two respected instances of associativity give the second. -/
theorem respectsAssoc_of_hexagon' (σ₁ : RespectsSymm ea ef') (σ₂ : RespectsSymm e₂ e₃)
    (σ₃ : RespectsSymm eg' eq') (h₁ : RespectsAssoc ea et ed e₂)
    (h₃ : RespectsAssoc ef' et eg' e₅) : RespectsAssoc ed e₃ eq' e₅ := by
  intro i j h Y Z X
  have S := (((commSq_hexagon_left (et := et) σ₁ h X Y Z).horiz_comp
    ((h₃.commSq h Y X Z).horiz_comp (commSq_hexagon_right (e₅ := e₅) σ₃ h X Y Z)))).w
  simp only [← Functor.map_comp, ← L.σ_hexagon a t d s₂ s₃ s₁ s₄ s₅ s₆,
    ← L'.σ_hexagon a t d s₂ s₃ s₁ s₄ s₅ s₆] at S
  have S₁ := ((h₁.commSq h X Y Z).horiz_comp (commSq_hexagon_symm (ed := ed) σ₂ h X Y Z)).w
  rw [← cancel_epi ((L'.α a t d s₂ h _ _ _).hom ≫ (L'.σ s₂ s₃ h (((hom T).app i j h).obj X)
      (L'.times d h (((hom U).app i j h).obj Y) (((hom V).app i j h).obj Z))).hom)]
  simp only [Functor.map_comp, Category.assoc] at S S₁ ⊢
  rw [reassoc_of% S₁]
  exact S.symm

end Canon.LevelHom.Comparison

end
