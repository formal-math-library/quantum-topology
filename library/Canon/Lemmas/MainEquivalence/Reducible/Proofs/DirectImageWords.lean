import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorSeparation
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedWords

/-!
# Direct images of words with labels in a product

Let two functors agree on the words with labels in `B`.  Then their composites with direct images
agree on the words with labels in `B × B₂`.

## Main result

* `SatakeTheory.MainEquivalence.AgreeOnWords.directImage`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

/-- Local systems with values in a product. -/
theorem exists_localSystems_prod_iso {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (L L' : Prestack k) : ∃ e : localSystems X (prod L L') ≅
        prod (localSystems X L') (localSystems X L),
      e.hom ≫ prod.snd _ _ = localSystemsMap X (prod.fst L L') ∧
        e.hom ≫ prod.fst _ _ = localSystemsMap X (prod.snd L L') := by
  let e := localSystemsProdIso X L L'
  have h₁ : e.hom ≫ prod.fst _ _ = localSystemsMap X (prod.fst L L') :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
  have h₂ : e.hom ≫ prod.snd _ _ = localSystemsMap X (prod.snd L L') :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  let s (P Q : Prestack k) : prod P Q ⟶ prod Q P := prod.lift (prod.snd P Q) (prod.fst P Q)
  have hs (P Q : Prestack k) : s P Q ≫ s Q P = 𝟙 _ := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp]
    · rw [Category.assoc, prod.lift_snd, prod.lift_fst, Category.id_comp]
  refine ⟨e ≪≫ ⟨s _ _, s _ _, hs _ _, hs _ _⟩, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, prod.lift_snd, h₁]
  · rw [Iso.trans_hom, Category.assoc, prod.lift_fst, h₂]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {B B₂ : Prestack k} {𝒱 𝒱₂ 𝒲 𝒲₂ : Type*} [Category* 𝒱]
  [Category* 𝒱₂] [Category* 𝒲] [Category* 𝒲₂] {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱}

/-- Maps of values on two factors, after maps of labels with a left inverse. -/
theorem comp_map_eq_of_labels {V₂ : 𝒱₂ ⥤ sheafColours B₂} {E₂ : 𝒲₂ ⥤ 𝒱₂} {Z : Prestack k}
    (p : Z ⟶ localSystems X B) (q : Z ⟶ localSystems X B₂) {m n : ℕ}
    {f : pointTuples X m ⟶ pointTuples X n} {M' : sheafColours (prod Z (pointTuples X m))}
    {M : sheafColours (prod Z (pointTuples X n))}
    {μ₀ : M' ⟶ (colourPullback (prod.map (𝟙 Z) f)).obj M} {T T₁ : 𝒱 × (Fin n → 𝒲)} {t : T ⟶ T₁}
    {t' : T₁ ⟶ T} {T₂ T₃ : 𝒱₂ × (Fin n → 𝒲₂)} {t₂ : T₂ ⟶ T₃} {t₂' : T₃ ⟶ T₂}
    {A' : sheafColours (prod (localSystems X B) (pointTuples X m))}
    {C' : sheafColours (prod (localSystems X B₂) (pointTuples X m))}
    {φ : A' ⟶ (colourPullback (prod.map (𝟙 _) f)).obj ((wordValues x V E n).obj T₁)}
    {ψ : C' ⟶ (colourPullback (prod.map (𝟙 _) f)).obj ((wordValues x V₂ E₂ n).obj T₃)}
    {s : M ⟶ (colourPullback (prod.map p (𝟙 _))).obj ((wordValues x V E n).obj T) ⊗
      (colourPullback (prod.map q (𝟙 _))).obj ((wordValues x V₂ E₂ n).obj T₂)}
    {s' : M' ⟶ (colourPullback (prod.map p (𝟙 _))).obj A' ⊗
      (colourPullback (prod.map q (𝟙 _))).obj C'}
    (h : μ₀ ≫ (colourPullback (prod.map (𝟙 Z) f)).map
      (s ≫ ((colourPullback (prod.map p (𝟙 _))).map ((wordValues x V E n).map t) ⊗ₘ
        (colourPullback (prod.map q (𝟙 _))).map ((wordValues x V₂ E₂ n).map t₂))) =
          s' ≫ pairValues p q f φ ψ) (ht : t ≫ t' = 𝟙 T) (ht₂ : t₂ ≫ t₂' = 𝟙 T₂) :
    μ₀ ≫ (colourPullback (prod.map (𝟙 Z) f)).map s = s' ≫ pairValues p q f
      (φ ≫ (colourPullback (prod.map (𝟙 _) f)).map ((wordValues x V E n).map t'))
      (ψ ≫ (colourPullback (prod.map (𝟙 _) f)).map ((wordValues x V₂ E₂ n).map t₂')) :=
  comp_map_eq_of_section _ _ _ h
    (by rw [← Functor.map_comp, ht, CategoryTheory.Functor.map_id])
    (by rw [← Functor.map_comp, ht₂, CategoryTheory.Functor.map_id])

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒱₂] [MonoidalCategory 𝒲] [MonoidalCategory 𝒲₂]
  [V.Monoidal] [E.Monoidal] (V₂ : 𝒱₂ ⥤ sheafColours B₂) [V₂.Monoidal] (E₂ : 𝒲₂ ⥤ 𝒱₂) [E₂.Monoidal]

/-- Values of exterior products separate, with maps of labels. -/
theorem exists_separatedValues_labels :
    ∃ σ : ∀ {n : ℕ} (U : 𝒱 × 𝒱₂) (W : Fin n → 𝒲 × 𝒲₂),
        (wordValues x (exteriorValues V V₂) (E.prod E₂) n).obj (U, W) ≅
          (restrictTuples X (prod.fst B B₂) n).obj
              ((wordValues x V E n).obj (U.1, fun j => (W j).1)) ⊗
            (restrictTuples X (prod.snd B B₂) n).obj
              ((wordValues x V₂ E₂ n).obj (U.2, fun j => (W j).2)),
      (∀ {n : ℕ} {U U' : 𝒱 × 𝒱₂} (u : U ⟶ U') {W W' : Fin n → 𝒲 × 𝒲₂} (w : W ⟶ W'),
        (wordValues x (exteriorValues V V₂) (E.prod E₂) n).map (Prod.mkHom u w) ≫ (σ U' W').hom =
          (σ U W).hom ≫ ((restrictTuples X (prod.fst B B₂) n).map
              ((wordValues x V E n).map (Prod.mkHom u.1 fun j => (w j).1)) ⊗ₘ
            (restrictTuples X (prod.snd B B₂) n).map
              ((wordValues x V₂ E₂ n).map (Prod.mkHom u.2 fun j => (w j).2)))) ∧
      (∀ {n : ℕ} (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
        (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱 × 𝒱₂)
        (W : Fin (n + 1) → 𝒲 × 𝒲₂),
        exchangeValues x (exteriorValues V V₂) (E.prod E₂) i hs U W ≫
            (colourPullback (prod.map (𝟙 _) s)).map (σ U (W ∘ exchangeIndex i)).hom =
          (σ U W).hom ≫ pairValues (localSystemsMap X (prod.fst B B₂))
            (localSystemsMap X (prod.snd B B₂)) s
              (exchangeValues x V E i hs U.1 fun j => (W j).1)
              (exchangeValues x V₂ E₂ i hs U.2 fun j => (W j).2)) ∧
      (∀ {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
        (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
        (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱 × 𝒱₂)
        (W₀ : 𝒲 × 𝒲₂) (W : Fin n → 𝒲 × 𝒲₂),
        moveValues (exteriorValues V V₂) (E.prod E₂) h₀ hf U W₀ W ≫
            (colourPullback (prod.map (𝟙 _) f)).map (σ U (Fin.cons W₀ W)).hom =
          (σ (U ⊗ (E.prod E₂).obj W₀) W).hom ≫ pairValues (localSystemsMap X (prod.fst B B₂))
            (localSystemsMap X (prod.snd B B₂)) f
              ((moveValues V E h₀ hf U.1 W₀.1 fun j => (W j).1) ≫
                (colourPullback (prod.map (𝟙 _) f)).map ((wordValues x V E (n + 1)).map
                  (Prod.mkHom (𝟙 U.1) (ofCons (𝟙 W₀.1) fun j => 𝟙 (W j).1))))
              ((moveValues V₂ E₂ h₀ hf U.2 W₀.2 fun j => (W j).2) ≫
                (colourPullback (prod.map (𝟙 _) f)).map ((wordValues x V₂ E₂ (n + 1)).map
                  (Prod.mkHom (𝟙 U.2) (ofCons (𝟙 W₀.2) fun j => 𝟙 (W j).2))))) ∧
      ∀ {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
        (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
        (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱 × 𝒱₂)
        (W₀ : 𝒲 × 𝒲₂) (W : Fin (n + 1) → 𝒲 × 𝒲₂),
        joinValues x (exteriorValues V V₂) (E.prod E₂) h₀ hf U W₀ W ≫
            (colourPullback (prod.map (𝟙 _) f)).map (σ U (Fin.cons W₀ W)).hom =
          (σ U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ)).hom ≫
            pairValues (localSystemsMap X (prod.fst B B₂)) (localSystemsMap X (prod.snd B B₂)) f
              (((wordValues x V E (n + 1)).map
                (Prod.mkHom (𝟙 U.1) (toCons (𝟙 (W₀.1 ⊗ (W 0).1)) fun j => 𝟙 (W j.succ).1)) ≫
                joinValues x V E h₀ hf U.1 W₀.1 fun j => (W j).1) ≫
                (colourPullback (prod.map (𝟙 _) f)).map ((wordValues x V E (n + 2)).map
                  (Prod.mkHom (𝟙 U.1) (ofCons (𝟙 W₀.1) fun j => 𝟙 (W j).1))))
              (((wordValues x V₂ E₂ (n + 1)).map
                (Prod.mkHom (𝟙 U.2) (toCons (𝟙 (W₀.2 ⊗ (W 0).2)) fun j => 𝟙 (W j.succ).2)) ≫
                joinValues x V₂ E₂ h₀ hf U.2 W₀.2 fun j => (W j).2) ≫
                (colourPullback (prod.map (𝟙 _) f)).map ((wordValues x V₂ E₂ (n + 2)).map
                  (Prod.mkHom (𝟙 U.2) (ofCons (𝟙 W₀.2) fun j => 𝟙 (W j).2)))) := by
  obtain ⟨σ, hσ, he, hm, hj⟩ := exists_separatedValues x V E V₂ E₂
  refine ⟨σ, hσ, he, fun h₀ h₁ U W₀ W => ?_, fun h₀ h₁ U W₀ W => ?_⟩
  · exact comp_map_eq_of_labels x _ _ (hm h₀ h₁ U W₀ W)
      (Prod.ext (Category.comp_id _) (toCons_comp_ofCons Prod.fst W₀ W))
      (Prod.ext (Category.comp_id _) (toCons_comp_ofCons Prod.snd W₀ W))
  · have h₂ := hj h₀ h₁ U W₀ W
    rw [Category.assoc, comp_pairValues] at h₂
    exact comp_map_eq_of_labels x _ _ h₂
      (Prod.ext (Category.comp_id _) (toCons_comp_ofCons Prod.fst W₀ W))
      (Prod.ext (Category.comp_id _) (toCons_comp_ofCons Prod.snd W₀ W))

/-- **Functors that agree on words** agree on direct images of words with labels in a product. -/
theorem AgreeOnWords.directImage [IsProper X.hom] (hB₂ : IsPerfectArtinStack (localSystems X B₂))
    {R : sheafColours (localSystems X (prod B B₂)) ⥤ sheafColours (localSystems X B)}
    (a : colourPullback (localSystemsMap X (prod.fst B B₂)) ⊣ R) {𝒰 : Type*} [Category* 𝒰]
    {F F' : sheafColours (localSystems X B) ⥤ 𝒰} (h : AgreeOnWords x V E F F') :
    AgreeOnWords x (exteriorValues V V₂) (E.prod E₂) (R ⋙ F) (R ⋙ F') := by
  refine (exists_separatedValues_labels x (V := V) (E := E) V₂ E₂).elim fun σ hσ =>
    (exists_localSystems_prod_iso X B B₂).elim fun e he => (exists_pushedWords (x := x) (V := V)
      (E := E) (V₀ := exteriorValues V V₂) (E₀ := E.prod E₂) hB₂ e he.1 he.2 a).elim fun D hD =>
        hD.elim fun ρ hρ => h.elim fun Φ hΦ => ?_
  refine .of_isos (fun T P => ρ (σ T.1 T.2) P) (fun T P => (Φ _).app _) ?_ ?_ ?_ ?_
  · intro n T T' P P' g
    exact (hρ.1 (hσ.1 g.1.1 g.1.2) _ _ g.2).elim fun δ hδ => ⟨_, hδ, (Φ n).hom.naturality _⟩
  · intro n i s hs U W P
    exact (hρ.2 s (hσ.2.1 i hs U W) P).elim fun δ hδ => ⟨_, (Category.assoc _ _ _).trans hδ,
      comp_naturality ((Φ (n + 1)).hom.naturality _) (hΦ.1 n i s hs U.1 (fun j => (W j).1) _)⟩
  · intro n f h₀ h₁ U W₀ W P
    refine (hρ.2 f (hσ.2.2.1 h₀ h₁ U W₀ W) P).elim fun δ hδ => ⟨_, (Category.assoc _ _ _).trans hδ,
      comp_naturality ((Φ n).hom.naturality _) ?_⟩
    rw [wordMap_comp]
    exact comp_naturality (hΦ.2.1 n f h₀ h₁ U.1 W₀.1 (fun j => (W j).1) _)
      ((Φ (n + 1)).hom.naturality _)
  · intro n f h₀ h₁ U W₀ W P
    refine (hρ.2 f (hσ.2.2.2 h₀ h₁ U W₀ W) P).elim fun δ hδ => ⟨_, (Category.assoc _ _ _).trans hδ,
      comp_naturality ((Φ (n + 1)).hom.naturality _) ?_⟩
    rw [wordMap_comp, comp_wordMap]
    exact comp_naturality (comp_naturality ((Φ (n + 1)).hom.naturality _)
      (hΦ.2.2 n f h₀ h₁ U.1 W₀.1 (fun j => (W j).1) _)) ((Φ (n + 2)).hom.naturality _)

end SatakeTheory.MainEquivalence

end
