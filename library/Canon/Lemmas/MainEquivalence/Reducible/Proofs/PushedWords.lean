import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordLabels

/-!
# Direct images of words

Let `S` be a perfect Artin stack, and let the local systems with values in `B₀` be the product of
`S` with the local systems with values in `B`.  Direct images of words whose values are exterior
products are words again, with all maps of labels and all maps between the tuples of points.

## Main results

* `SatakeTheory.MainEquivalence.exists_pushedIntegrals_of_iso`: integrals.
* `SatakeTheory.MainEquivalence.exists_pushedWords`: words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

theorem comp_map_square {𝒜 𝒰 : Type*} [Category* 𝒜] [Category* 𝒰] (R : 𝒜 ⥤ 𝒰) {b b' c c' : 𝒜}
    {d d' : 𝒰} {a : d ⟶ d'} {r : d ⟶ R.obj b} {r' : d' ⟶ R.obj b'} {m : b ⟶ b'}
    (h : a ≫ r' = r ≫ R.map m) {t : b ⟶ c} {t' : b' ⟶ c'} {n : c ⟶ c'} (h' : m ≫ t' = t ≫ n) :
    a ≫ r' ≫ R.map t' = (r ≫ R.map t) ≫ R.map n := by
  rw [← Category.assoc, h, Category.assoc, ← R.map_comp, h', R.map_comp, Category.assoc]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Maps of integrals of products with a crystal. -/
abbrev valuesMap {T : Prestack k} {ι κ : Type u} [Fintype ι] [Fintype κ]
    (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι) {A : sheafColours (prod T (tuplesDeRham X κ))}
    {A' : sheafColours (prod T (tuplesDeRham X ι))}
    (φ : A ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A') (P : sheafColours (tuplesDeRham X ι)) :
    (integrate X T κ).obj (A ⊗ (colourPullback (prod.snd _ _)).obj ((colourPullback f).obj P)) ⟶
      (integrate X T ι).obj (A' ⊗ (colourPullback (prod.snd _ _)).obj P) :=
  integralMap f ((φ ⊗ₘ eqToHom (colourPullback_obj_eq (prod.map_snd _ _).symm P)) ≫
    μ (colourPullback _) _ _)

/-- Maps of integrals are natural in the values. -/
theorem valuesMap_naturality {T : Prestack k} {ι κ : Type u} [Fintype ι]
    [Fintype κ] (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι)
    {A B : sheafColours (prod T (tuplesDeRham X κ))}
    {A' B' : sheafColours (prod T (tuplesDeRham X ι))}
    {φ : A ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A'}
    {ψ : B ⟶ (colourPullback (prod.map (𝟙 T) f)).obj B'} {a : A ⟶ B} {b : A' ⟶ B'}
    (h : a ≫ ψ = φ ≫ (colourPullback (prod.map (𝟙 T) f)).map b)
    (P : sheafColours (tuplesDeRham X ι)) :
    (integrate X T κ).map (a ⊗ₘ 𝟙 _) ≫ valuesMap f ψ P =
      valuesMap f φ P ≫ (integrate X T ι).map (b ⊗ₘ 𝟙 _) :=
  integralMap_naturality (tensorHom_comp_μ (colourPullback _) h (by simp))

/-- **Direct images of integrals of exterior products**, up to isomorphism. -/
theorem exists_pushedIntegrals_of_iso {S L Z : Prestack k}
    (hS : IsPerfectArtinStack S) (e : Z ≅ prod S L) {p : Z ⟶ L} {q : Z ⟶ S}
    (hp : e.hom ≫ prod.snd S L = p) (hq : e.hom ≫ prod.fst S L = q)
    {R : sheafColours Z ⥤ sheafColours L} (adj : colourPullback p ⊣ R) :
    ∃ (D : ∀ {ι : Type u} [Fintype ι], sheafColours (prod S (tuplesDeRham X ι)) →
          sheafColours (tuplesDeRham X ι) → sheafColours (tuplesDeRham X ι))
      (ρ : ∀ {ι : Type u} [Fintype ι] {M : sheafColours (prod Z (tuplesDeRham X ι))}
        {A : sheafColours (prod L (tuplesDeRham X ι))}
        {C : sheafColours (prod S (tuplesDeRham X ι))}
        (_ : M ≅ (colourPullback (prod.map p (𝟙 _))).obj A ⊗
          (colourPullback (prod.map q (𝟙 _))).obj C) (P : sheafColours (tuplesDeRham X ι)),
          (integrate X L ι).obj (A ⊗ (colourPullback (prod.snd _ _)).obj (D C P)) ≅
            R.obj ((integrate X Z ι).obj (M ⊗ (colourPullback (prod.snd _ _)).obj P))),
      (∀ {ι : Type u} [Fintype ι] {M M' : sheafColours (prod Z (tuplesDeRham X ι))}
        {A A' : sheafColours (prod L (tuplesDeRham X ι))}
        {C C' : sheafColours (prod S (tuplesDeRham X ι))}
        {s : M ≅ (colourPullback (prod.map p (𝟙 _))).obj A ⊗
          (colourPullback (prod.map q (𝟙 _))).obj C}
        {s' : M' ≅ (colourPullback (prod.map p (𝟙 _))).obj A' ⊗
          (colourPullback (prod.map q (𝟙 _))).obj C'} {m : M ⟶ M'} {φ : A ⟶ A'} {ψ : C ⟶ C'}
        (_ : m ≫ s'.hom = s.hom ≫ ((colourPullback (prod.map p (𝟙 _))).map φ ⊗ₘ
          (colourPullback (prod.map q (𝟙 _))).map ψ)) {P P' : sheafColours (tuplesDeRham X ι)}
        (χ : P ⟶ P'), ∃ δ : D C P ⟶ D C' P',
          (integrate X L ι).map (φ ⊗ₘ (colourPullback (prod.snd _ _)).map δ) ≫ (ρ s' P').hom =
            (ρ s P).hom ≫ R.map ((integrate X Z ι).map
              (m ⊗ₘ (colourPullback (prod.snd _ _)).map χ))) ∧
      ∀ {ι κ : Type u} [Fintype ι] [Fintype κ] (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι)
        {M' : sheafColours (prod Z (tuplesDeRham X κ))}
        {M : sheafColours (prod Z (tuplesDeRham X ι))}
        {A' : sheafColours (prod L (tuplesDeRham X κ))}
        {A : sheafColours (prod L (tuplesDeRham X ι))}
        {C' : sheafColours (prod S (tuplesDeRham X κ))}
        {C : sheafColours (prod S (tuplesDeRham X ι))}
        {s' : M' ≅ (colourPullback (prod.map p (𝟙 _))).obj A' ⊗
          (colourPullback (prod.map q (𝟙 _))).obj C'}
        {s : M ≅ (colourPullback (prod.map p (𝟙 _))).obj A ⊗
          (colourPullback (prod.map q (𝟙 _))).obj C}
        {m : M' ⟶ (colourPullback (prod.map (𝟙 Z) f)).obj M}
        {φ : A' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj A}
        {ψ : C' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj C}
        (_ : m ≫ (colourPullback (prod.map (𝟙 Z) f)).map s.hom = s'.hom ≫ pairValues p q f φ ψ)
        (P : sheafColours (tuplesDeRham X ι)),
        ∃ δ : D C' ((colourPullback f).obj P) ⟶ (colourPullback f).obj (D C P),
          (integrate X L κ).map (𝟙 A' ⊗ₘ (colourPullback (prod.snd _ _)).map δ) ≫
              valuesMap f φ (D C P) ≫ (ρ s P).hom =
            (ρ s' _).hom ≫ R.map (valuesMap f m P) := by
  obtain ⟨D, ρ, h, h'⟩ := exists_pushedIntegrals (X := X) hS e hp hq adj
  refine ⟨D, fun {ι _ M A C} s P => ρ A C P ≪≫ R.mapIso ((integrate X Z ι).mapIso
    (s.symm ⊗ᵢ Iso.refl _)), ?_, ?_⟩
  · intro ι _ M M' A A' C C' s s' m φ ψ hm P P' χ
    obtain ⟨δ, hδ⟩ := h φ ψ χ
    refine ⟨δ, ?_⟩
    have h₁ : ((colourPullback (prod.map p (𝟙 _))).map φ ⊗ₘ
        (colourPullback (prod.map q (𝟙 _))).map ψ) ≫ s'.inv = s.inv ≫ m := by
      rw [Iso.comp_inv_eq, Category.assoc, hm, Iso.inv_hom_id_assoc]
    have h₂ : (((colourPullback (prod.map p (𝟙 _))).map φ ⊗ₘ
        (colourPullback (prod.map q (𝟙 _))).map ψ) ⊗ₘ (colourPullback (prod.snd _ _)).map χ) ≫
          (s'.inv ⊗ₘ 𝟙 _) = (s.inv ⊗ₘ 𝟙 _) ≫ (m ⊗ₘ (colourPullback (prod.snd _ _)).map χ) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁, Category.comp_id,
        Category.id_comp]
    exact comp_map_square R hδ (((integrate X Z ι).map_comp _ _).symm.trans
      ((congrArg (integrate X Z ι).map h₂).trans ((integrate X Z ι).map_comp _ _)))
  · intro ι κ _ _ f M' M A' A C' C s' s m φ ψ hm P
    obtain ⟨δ, hδ⟩ := h' f φ ψ P
    refine ⟨δ, ?_⟩
    have h₁ : s'.inv ≫ m =
        pairValues p q f φ ψ ≫ (colourPullback (prod.map (𝟙 Z) f)).map s.inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% hm, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans
      (comp_map_square R ((Category.assoc _ _ _).trans hδ) (valuesMap_naturality f h₁ P).symm)

variable {x : point k ⟶ schemeDeRham X} {B B₀ : Prestack k} {𝒱 𝒱₀ 𝒲 𝒲₀ : Type*} [Category* 𝒱]
  [Category* 𝒱₀] [Category* 𝒲] [Category* 𝒲₀] {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱}
  {V₀ : 𝒱₀ ⥤ sheafColours B₀} {E₀ : 𝒲₀ ⥤ 𝒱₀}

theorem labelWords_map_crystal {n : ℕ} (T : 𝒱 × (Fin n → 𝒲)) {P P' : sheafColours (pointTuples X n)}
    (δ : P ⟶ P') : (labelWords x V E n).map (Prod.mkHom (𝟙 T) δ) =
      (integrate X (localSystems X B) _).map (𝟙 ((wordValues x V E n).obj T) ⊗ₘ
        (colourPullback (prod.snd _ _)).map δ) :=
  congrArg (fun g => (integrate X (localSystems X B) _).map
    (g ⊗ₘ (colourPullback (prod.snd _ _)).map δ)) ((wordValues x V E n).map_id T)

/-- **Direct images of words** with labels in a product. -/
theorem exists_pushedWords {S : Prestack k} (hS : IsPerfectArtinStack S)
    (e : localSystems X B₀ ≅ prod S (localSystems X B)) {p : localSystems X B₀ ⟶ localSystems X B}
    {q : localSystems X B₀ ⟶ S} (hp : e.hom ≫ prod.snd _ _ = p) (hq : e.hom ≫ prod.fst _ _ = q)
    {R : sheafColours (localSystems X B₀) ⥤ sheafColours (localSystems X B)}
    (adj : colourPullback p ⊣ R) :
    ∃ (D : ∀ {n : ℕ}, sheafColours (prod S (pointTuples X n)) →
          sheafColours (pointTuples X n) → sheafColours (pointTuples X n))
      (ρ : ∀ {n : ℕ} {T₀ : 𝒱₀ × (Fin n → 𝒲₀)} {T : 𝒱 × (Fin n → 𝒲)}
        {C : sheafColours (prod S (pointTuples X n))} (_ : (wordValues x V₀ E₀ n).obj T₀ ≅
          (colourPullback (prod.map p (𝟙 _))).obj ((wordValues x V E n).obj T) ⊗
            (colourPullback (prod.map q (𝟙 _))).obj C) (P : sheafColours (pointTuples X n)),
          (labelWords x V E n).obj (T, D C P) ≅ R.obj ((labelWords x V₀ E₀ n).obj (T₀, P))),
      (∀ {n : ℕ} {T₀ T₀' : 𝒱₀ × (Fin n → 𝒲₀)} {T T' : 𝒱 × (Fin n → 𝒲)}
        {C C' : sheafColours (prod S (pointTuples X n))} {s : (wordValues x V₀ E₀ n).obj T₀ ≅
          (colourPullback (prod.map p (𝟙 _))).obj ((wordValues x V E n).obj T) ⊗
            (colourPullback (prod.map q (𝟙 _))).obj C} {s' : (wordValues x V₀ E₀ n).obj T₀' ≅
          (colourPullback (prod.map p (𝟙 _))).obj ((wordValues x V E n).obj T') ⊗
            (colourPullback (prod.map q (𝟙 _))).obj C'} {t₀ : T₀ ⟶ T₀'} {t : T ⟶ T'} {ψ : C ⟶ C'}
        (_ : (wordValues x V₀ E₀ n).map t₀ ≫ s'.hom = s.hom ≫
          ((colourPullback (prod.map p (𝟙 _))).map ((wordValues x V E n).map t) ⊗ₘ
            (colourPullback (prod.map q (𝟙 _))).map ψ)) (P P' : sheafColours (pointTuples X n))
        (χ : P ⟶ P'), ∃ δ : D C P ⟶ D C' P',
          (labelWords x V E n).map (Prod.mkHom t δ) ≫ (ρ s' P').hom =
            (ρ s P).hom ≫ R.map ((labelWords x V₀ E₀ n).map (Prod.mkHom t₀ χ))) ∧
      ∀ {m n : ℕ} (f : pointTuples X m ⟶ pointTuples X n) {T₀' : 𝒱₀ × (Fin m → 𝒲₀)}
        {T₀ : 𝒱₀ × (Fin n → 𝒲₀)} {T' : 𝒱 × (Fin m → 𝒲)} {T : 𝒱 × (Fin n → 𝒲)}
        {C' : sheafColours (prod S (pointTuples X m))} {C : sheafColours (prod S (pointTuples X n))}
        {s' : (wordValues x V₀ E₀ m).obj T₀' ≅
          (colourPullback (prod.map p (𝟙 _))).obj ((wordValues x V E m).obj T') ⊗
            (colourPullback (prod.map q (𝟙 _))).obj C'} {s : (wordValues x V₀ E₀ n).obj T₀ ≅
          (colourPullback (prod.map p (𝟙 _))).obj ((wordValues x V E n).obj T) ⊗
            (colourPullback (prod.map q (𝟙 _))).obj C}
        {φ₀ : (wordValues x V₀ E₀ m).obj T₀' ⟶
          (colourPullback (prod.map (𝟙 _) f)).obj ((wordValues x V₀ E₀ n).obj T₀)}
        {φ : (wordValues x V E m).obj T' ⟶
          (colourPullback (prod.map (𝟙 _) f)).obj ((wordValues x V E n).obj T)}
        {ψ : C' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj C}
        (_ : φ₀ ≫ (colourPullback (prod.map (𝟙 _) f)).map s.hom = s'.hom ≫ pairValues p q f φ ψ)
        (P : sheafColours (pointTuples X n)),
        ∃ δ : D C' ((colourPullback f).obj P) ⟶ (colourPullback f).obj (D C P),
          (labelWords x V E m).map (Prod.mkHom (𝟙 T') δ) ≫ wordMap φ (D C P) ≫ (ρ s P).hom =
            (ρ s' _).hom ≫ R.map (wordMap φ₀ P) := by
  obtain ⟨D, ρ, hρ, hf⟩ := exists_pushedIntegrals_of_iso (X := X) hS e hp hq adj
  refine ⟨D, fun s P => ρ s P, fun h P P' χ => hρ h χ,
    fun {m n} f {T₀' T₀ T' T C' C s' s φ₀ φ ψ} h P => ?_⟩
  obtain ⟨δ, hδ⟩ := hf f h P
  refine ⟨δ, ?_⟩
  rw [labelWords_map_crystal]
  exact hδ

end SatakeTheory.MainEquivalence

end
