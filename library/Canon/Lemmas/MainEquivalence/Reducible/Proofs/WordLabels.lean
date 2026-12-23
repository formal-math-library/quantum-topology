import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps

/-!
# Maps of labels in words

Maps of labels may be moved out of a map of words.  Two functors agree on words if they agree on
objects isomorphic to the words, with maps that are carried to all maps of words.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ofCons`: maps from a tuple with a new first entry.
* `SatakeTheory.MainEquivalence.pairValues_comp`: maps of values on two factors are natural.
* `SatakeTheory.MainEquivalence.wordMap_comp`, `SatakeTheory.MainEquivalence.comp_wordMap`: maps of
  labels and maps of words.
* `SatakeTheory.MainEquivalence.AgreeOnWords.of_isos`: functors that agree on isomorphic objects.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section Squares

variable {𝒜 𝒰 : Type*} [Category* 𝒜] [Category* 𝒰] {F F' : 𝒜 ⥤ 𝒰}

/-- Composites of natural squares. -/
theorem comp_naturality {a b c : 𝒜} {m : a ⟶ b} {n : b ⟶ c} {α : F.obj a ⟶ F'.obj a}
    {β : F.obj b ⟶ F'.obj b} {γ : F.obj c ⟶ F'.obj c} (h : F.map m ≫ β = α ≫ F'.map m)
    (h' : F.map n ≫ γ = β ≫ F'.map n) : F.map (m ≫ n) ≫ γ = α ≫ F'.map (m ≫ n) := by
  rw [F.map_comp, F'.map_comp, Category.assoc, h', reassoc_of% h]

/-- Conjugates of a natural square. -/
theorem map_comp_conjugate {a a' b b' : 𝒜} {t : a ≅ b} {t' : a' ≅ b'} {m : b' ⟶ b} {n : a' ⟶ a}
    (h : n ≫ t.hom = t'.hom ≫ m) {φ : F.obj a ⟶ F'.obj a} {φ' : F.obj a' ⟶ F'.obj a'}
    (hφ : F.map n ≫ φ = φ' ≫ F'.map n) : F.map m ≫ F.map t.inv ≫ φ ≫ F'.map t.hom =
      (F.map t'.inv ≫ φ' ≫ F'.map t'.hom) ≫ F'.map m := by
  obtain rfl : m = t'.inv ≫ n ≫ t.hom := by rw [h, Iso.inv_hom_id_assoc]
  simp [reassoc_of% hφ]

end Squares

section Tuples

variable {𝒲 : Type*} [Category* 𝒲] {n : ℕ}

/-- A map from a tuple given by maps from its first entry and from the others. -/
def ofCons {W : Fin (n + 1) → 𝒲} {W₀ : 𝒲} {W' : Fin n → 𝒲} (w₀ : W₀ ⟶ W 0)
    (w : ∀ j : Fin n, W' j ⟶ W j.succ) : (Fin.cons W₀ W' : Fin (n + 1) → 𝒲) ⟶ W :=
  Fin.cases w₀ w

theorem toCons_comp_ofCons {𝒵 : Type*} (g : 𝒵 → 𝒲) (W₀ : 𝒵) (W : Fin n → 𝒵) :
    (toCons (𝟙 (g W₀)) fun j => 𝟙 (g (W j)) :
        (fun j => g ((Fin.cons W₀ W : Fin (n + 1) → 𝒵) j)) ⟶ Fin.cons (g W₀) fun j => g (W j)) ≫
      ofCons (𝟙 (g W₀)) (fun j => 𝟙 (g (W j))) = 𝟙 _ :=
  funext (Fin.cases (Category.comp_id _) fun _ => Category.comp_id _)

end Tuples

variable {k : Type u} [Field k] [CharZero k]

section Pairs

variable {L S Z Y Y' : Prestack k} (p : Z ⟶ L) (q : Z ⟶ S) (f : Y' ⟶ Y)
  {A' A₀ : sheafColours (prod L Y')} {A A₁ : sheafColours (prod L Y)}
  {C' C₀ : sheafColours (prod S Y')} {C C₁ : sheafColours (prod S Y)}

/-- Maps of values on two factors are natural in the target. -/
theorem pairValues_comp (φ : A' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj A)
    (ψ : C' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj C) (a : A ⟶ A₁) (c : C ⟶ C₁) :
    pairValues p q f φ ψ ≫ (colourPullback (prod.map (𝟙 Z) f)).map
        ((colourPullback (prod.map p (𝟙 Y))).map a ⊗ₘ (colourPullback (prod.map q (𝟙 Y))).map c) =
      pairValues p q f (φ ≫ (colourPullback (prod.map (𝟙 L) f)).map a)
        (ψ ≫ (colourPullback (prod.map (𝟙 S) f)).map c) := by
  have h₁ := colourPullback_map_comp_eqToHom (prodMap_square p f).symm a
  have h₂ := colourPullback_map_comp_eqToHom (prodMap_square q f).symm c
  rw [pairValues, pairValues, Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, h₁, h₂]

/-- Maps of values on two factors are natural in the source. -/
theorem comp_pairValues (a : A₀ ⟶ A') (c : C₀ ⟶ C')
    (φ : A' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj A)
    (ψ : C' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj C) :
    ((colourPullback (prod.map p (𝟙 _))).map a ⊗ₘ (colourPullback (prod.map q (𝟙 _))).map c) ≫
      pairValues p q f φ ψ = pairValues p q f (a ≫ φ) (c ≫ ψ) := by
  rw [pairValues, pairValues, tensorHom_comp_tensorHom_assoc, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]

/-- Maps of values on two factors, after a section. -/
theorem comp_map_eq_of_section {φ : A' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj A₁}
    {ψ : C' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj C₁} {M' : sheafColours (prod Z Y')}
    {M : sheafColours (prod Z Y)} {m : M' ⟶ (colourPullback (prod.map (𝟙 Z) f)).obj M}
    {s : M ⟶ (colourPullback (prod.map p (𝟙 _))).obj A ⊗ (colourPullback (prod.map q (𝟙 _))).obj C}
    {s' : M' ⟶ (colourPullback (prod.map p (𝟙 _))).obj A' ⊗
      (colourPullback (prod.map q (𝟙 _))).obj C'} {a : A ⟶ A₁} {c : C ⟶ C₁}
    (h : m ≫ (colourPullback (prod.map (𝟙 Z) f)).map
      (s ≫ ((colourPullback (prod.map p (𝟙 _))).map a ⊗ₘ
        (colourPullback (prod.map q (𝟙 _))).map c)) = s' ≫ pairValues p q f φ ψ)
    {a' : A₁ ⟶ A} {c' : C₁ ⟶ C} (ha : a ≫ a' = 𝟙 A) (hc : c ≫ c' = 𝟙 C) :
    m ≫ (colourPullback (prod.map (𝟙 Z) f)).map s =
      s' ≫ pairValues p q f (φ ≫ (colourPullback (prod.map (𝟙 L) f)).map a')
        (ψ ≫ (colourPullback (prod.map (𝟙 S) f)).map c') := by
  rw [← pairValues_comp, ← reassoc_of% h, ← Functor.map_comp, Category.assoc,
    tensorHom_comp_tensorHom, ← Functor.map_comp, ← Functor.map_comp, ha, hc,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id, Category.comp_id]

end Pairs

variable {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X} {B : Prestack k}
  {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲] {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱}

variable (x V E) in
theorem wordValues_map_toCons {𝒵 : Type*} (g : 𝒵 → 𝒲) {n : ℕ} (U : 𝒱) (W₀ : 𝒵) (W : Fin n → 𝒵) :
    (wordValues x V E (n + 1)).map (Prod.mkHom (𝟙 U) (toCons (𝟙 (g W₀)) fun j => 𝟙 (g (W j)) :
        (fun j => g ((Fin.cons W₀ W : Fin (n + 1) → 𝒵) j)) ⟶ Fin.cons (g W₀) fun j => g (W j))) ≫
      (wordValues x V E (n + 1)).map (Prod.mkHom (𝟙 U) (ofCons (𝟙 (g W₀)) fun j => 𝟙 (g (W j)))) =
        𝟙 _ := by
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  exact congrArg (wordValues x V E (n + 1)).map
    (Prod.ext (Category.comp_id _) (toCons_comp_ofCons g W₀ W))

variable [IsProper X.hom]

section Words

variable {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n}

/-- Maps of labels after a map of words. -/
theorem wordMap_comp {T : 𝒱 × (Fin m → 𝒲)} {T₁ T₂ : 𝒱 × (Fin n → 𝒲)}
    (φ : (wordValues x V E m).obj T ⟶
      (colourPullback (prod.map (𝟙 _) f)).obj ((wordValues x V E n).obj T₁)) (t : T₁ ⟶ T₂)
    (P : sheafColours (pointTuples X n)) :
    wordMap (φ ≫ (colourPullback (prod.map (𝟙 _) f)).map ((wordValues x V E n).map t)) P =
      wordMap φ P ≫ (labelWords x V E n).map (Prod.mkHom t (𝟙 P)) := by
  have h := wordMap_naturality (x := x) (V := V) (E := E) (a := 𝟙 T) (b := t) (φ₁ := φ)
    (φ₂ := φ ≫ (colourPullback (prod.map (𝟙 _) f)).map ((wordValues x V E n).map t))
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]) (𝟙 P)
  rw [← h, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).symm.trans
    (congrArg (· ≫ _) ((labelWords x V E m).map_id (T, (colourPullback f).obj P)).symm)

/-- Maps of labels before a map of words. -/
theorem comp_wordMap {T T' : 𝒱 × (Fin m → 𝒲)} {T₁ : 𝒱 × (Fin n → 𝒲)} (t : T ⟶ T')
    (φ : (wordValues x V E m).obj T' ⟶
      (colourPullback (prod.map (𝟙 _) f)).obj ((wordValues x V E n).obj T₁))
    (P : sheafColours (pointTuples X n)) :
    wordMap ((wordValues x V E m).map t ≫ φ) P =
      (labelWords x V E m).map (Prod.mkHom t (𝟙 _)) ≫ wordMap φ P := by
  have h := wordMap_naturality (x := x) (V := V) (E := E) (a := t) (b := 𝟙 T₁) (φ₂ := φ)
    (φ₁ := (wordValues x V E m).map t ≫ φ)
    (by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]) (𝟙 P)
  rw [CategoryTheory.Functor.map_id] at h
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) ((labelWords x V E n).map_id (T₁, P)).symm).trans h.symm)

end Words

/-- **Functors that agree on isomorphic objects**, with all maps of words, agree on words. -/
theorem AgreeOnWords.of_isos [MonoidalCategory 𝒱] [V.Monoidal] [MonoidalCategory 𝒲] [E.Monoidal]
    {𝒜 : Type*} [Category* 𝒜] {R : sheafColours (localSystems X B) ⥤ 𝒜} {𝒰 : Type*} [Category* 𝒰]
    {F F' : 𝒜 ⥤ 𝒰} {N : ∀ {n : ℕ}, 𝒱 × (Fin n → 𝒲) → sheafColours (pointTuples X n) → 𝒜}
    (τ : ∀ {n : ℕ} (T : 𝒱 × (Fin n → 𝒲)) (P : sheafColours (pointTuples X n)),
      N T P ≅ R.obj ((labelWords x V E n).obj (T, P)))
    (φ : ∀ {n : ℕ} (T : 𝒱 × (Fin n → 𝒲)) (P : sheafColours (pointTuples X n)),
      F.obj (N T P) ≅ F'.obj (N T P))
    (h : ∀ {n : ℕ} {T T' : 𝒱 × (Fin n → 𝒲)} {P P' : sheafColours (pointTuples X n)}
      (g : (T, P) ⟶ (T', P')), ∃ ν : N T P ⟶ N T' P',
        ν ≫ (τ T' P').hom = (τ T P).hom ≫ R.map ((labelWords x V E n).map g) ∧
          F.map ν ≫ (φ T' P').hom = (φ T P).hom ≫ F'.map ν)
    (he : ∀ {n : ℕ} (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
      (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
      (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 1))),
      ∃ ν : N (U, W) ((colourPullback s).obj P) ⟶ N (U, W ∘ exchangeIndex i) P,
        ν ≫ (τ _ P).hom = (τ _ _).hom ≫ R.map (wordMap (exchangeValues x V E i hs U W) P) ∧
          F.map ν ≫ (φ _ P).hom = (φ _ _).hom ≫ F'.map ν)
    (hm : ∀ {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
      (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
      (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
      (W : Fin n → 𝒲) (P : sheafColours (pointTuples X (n + 1))),
      ∃ ν : N (U ⊗ E.obj W₀, W) ((colourPullback f).obj P) ⟶ N (U, Fin.cons W₀ W) P,
        ν ≫ (τ _ P).hom = (τ _ _).hom ≫ R.map (wordMap (moveValues V E h₀ hf U W₀ W) P) ∧
          F.map ν ≫ (φ _ P).hom = (φ _ _).hom ≫ F'.map ν)
    (hj : ∀ {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
      (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
      (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
      (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 2))),
      ∃ ν : N (U, Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ((colourPullback f).obj P) ⟶
          N (U, Fin.cons W₀ W) P,
        ν ≫ (τ _ P).hom = (τ _ _).hom ≫ R.map (wordMap (joinValues x V E h₀ hf U W₀ W) P) ∧
          F.map ν ≫ (φ _ P).hom = (φ _ _).hom ≫ F'.map ν) :
    AgreeOnWords x V E (R ⋙ F) (R ⋙ F') := by
  refine ⟨fun n => NatIso.ofComponents (fun M => F.mapIso (τ M.1 M.2).symm ≪≫ φ M.1 M.2 ≪≫
    F'.mapIso (τ M.1 M.2)) fun g => ?_, fun n i s hs U W P => ?_, fun n f h₀ h₁ U W₀ W P => ?_,
      fun n f h₀ h₁ U W₀ W P => ?_⟩
  · exact (h g).elim fun ν hν => map_comp_conjugate hν.1 hν.2
  · exact (he i hs U W P).elim fun ν hν => map_comp_conjugate hν.1 hν.2
  · exact (hm h₀ h₁ U W₀ W P).elim fun ν hν => map_comp_conjugate hν.1 hν.2
  · exact (hj h₀ h₁ U W₀ W P).elim fun ν hν => map_comp_conjugate hν.1 hν.2

end SatakeTheory.MainEquivalence

end
