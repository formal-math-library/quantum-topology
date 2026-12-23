import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColours

/-!
# Pullbacks and further factors of the colours of words

The maps of values of words of labels pull back along squares of prestacks.  A further factor of the
label at `x` gives a further value, and this commutes with the maps of words.

## Main definitions and results

* `MainEquivalence.LabelWord.Hom.mapValues_comp_pullProduct`,
  `MainEquivalence.LabelWord.Hom.pullValues_comp_pullProduct`: maps of values pull back.
* `MainEquivalence.LabelWord.mulValues`: a further value.
* `MainEquivalence.LabelWord.Hom.pullValues_mul`: further values commute with maps of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Factors

variable {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* 𝒞] [MonoidalCategory 𝒞]

/-- Monoidal transformations restrict along monoidal functors. -/
theorem isMonoidal_whiskerLeft {𝒱 ℬ : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* ℬ]
    [MonoidalCategory ℬ] (V : 𝒱 ⥤ ℬ) [V.LaxMonoidal] {P : ℬ ⥤ 𝒞} [P.LaxMonoidal] {P' : ℬ ⥤ 𝒜}
    [P'.LaxMonoidal] {F : 𝒜 ⥤ 𝒞} [F.LaxMonoidal] (τ : P ⟶ P' ⋙ F) [NatTrans.IsMonoidal τ] :
    NatTrans.IsMonoidal (F₁ := V ⋙ P) (F₂ := (V ⋙ P') ⋙ F) (Functor.whiskerLeft V τ) where
  unit := by
    have h := NatTrans.IsMonoidal.unit (τ := τ)
    simp only [comp_ε] at h ⊢
    simp [reassoc_of% h]
  tensor a b := by
    have h := NatTrans.IsMonoidal.tensor (τ := τ) (V.obj a) (V.obj b)
    simp only [comp_μ] at h ⊢
    simp [reassoc_of% h]

private theorem tensorHom_tupleMap_congr (F : 𝒜 ⥤ 𝒞) [F.LaxMonoidal] {n : ℕ} {a : 𝒜}
    {b : Fin n → 𝒜} {x : 𝒞} {y : Fin n → 𝒞} {u u' : x ⟶ F.obj a} {w w' : ∀ j, y j ⟶ F.obj (b j)}
    (h : u = u') (h' : ∀ j, w j = w' j) :
    (u ⊗ₘ tupleMap F w) ≫ μ F a _ = (u' ⊗ₘ tupleMap F w') ≫ μ F a _ := by
  rw [h, funext h']

private theorem map_comp_inv_comp (F : 𝒜 ⥤ 𝒞) [F.Monoidal] {a b c : 𝒜} {x y z t t' : 𝒞}
    {m : x ⊗ y ⟶ z} {q : z ⟶ F.obj c} [IsIso q] {e : x ⟶ F.obj a} {e' : F.obj a ⟶ x}
    (he : e' ≫ e = 𝟙 _) {p : y ⟶ F.obj b} [IsIso p] {m' : a ⊗ b ⟶ c}
    (h : m ≫ q = (e ⊗ₘ p) ≫ μ F a b ≫ F.map m') {n : y ⟶ t} {r : x ⊗ t ⟶ t'} {n' : z ⟶ t'}
    (h' : x ◁ n ≫ r = m ≫ n') : F.map m' ≫ inv q ≫ n' = δ F a b ≫ (e' ⊗ₘ inv p ≫ n) ≫ r := by
  have h₁ : (e' ⊗ₘ inv p ≫ n) = (e' ⊗ₘ inv p) ≫ x ◁ n := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : m = (e ⊗ₘ p) ≫ μ F a b ≫ F.map m' ≫ inv q := by
    rw [← cancel_mono q, h]
    simp
  rw [h₁, Category.assoc, h', h₂, Category.assoc, tensorHom_comp_tensorHom_assoc, he,
    IsIso.inv_hom_id]
  simp

omit [MonoidalCategory 𝒜] [MonoidalCategory 𝒞] in
private theorem inv_comp_square {ℰ : Type*} [Category* ℰ] (F : 𝒜 ⥤ 𝒞) (G : ℰ ⥤ 𝒞) {a b c : 𝒜}
    {x y : 𝒞} {d e : ℰ} {p₁ : x ⟶ F.obj a} {p₂ : a ⟶ b} [IsIso p₂] {t : F.obj b ⟶ G.obj e}
    {t' : G.obj e ⟶ F.obj b} (ht : t ≫ t' = 𝟙 _) {p₃ : x ⟶ G.obj d} [IsIso p₃] {p₄ : d ⟶ e}
    (h : p₁ ≫ F.map p₂ ≫ t = p₃ ≫ G.map p₄) {m : a ⟶ c} {m₀ : x ⟶ y} {q : y ⟶ F.obj c}
    (h' : m₀ ≫ q = p₁ ≫ F.map m) : (inv p₃ ≫ m₀) ≫ q = G.map p₄ ≫ t' ≫ F.map (inv p₂ ≫ m) := by
  rw [Category.assoc, IsIso.inv_comp_eq, h', ← Category.assoc p₃, ← h]
  simp [reassoc_of% ht]

end Factors

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y₀ Y₀' B : Prestack k} {n : ℕ} {f : Y₀ ⟶ Y}
  {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} {f' : Y₀' ⟶ Y'} {p : Y ⟶ B} {p' : Y' ⟶ B} {p₀ : Y₀ ⟶ B}
  {p₀' : Y₀' ⟶ B}

/-- Pullback along a composite, as a monoidal functor. -/
theorem exists_colourPullback_comp_monoidal (h : g ≫ p' = p) :
    ∃ e : colourPullback p ⟶ colourPullback p' ⋙ colourPullback g, NatTrans.IsMonoidal e ∧
      ∀ A, e.app A = eqToHom (colourPullback_obj_of_comp h A) :=
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  ⟨(RankOne.pullbackColourMapOfEq hm h).hom, inferInstance, fun A =>
    (RankOne.exists_pullbackColourMapOfEq_app hm h A).choose_spec⟩

/-- **Products of values pull back along squares.** -/
theorem pullProduct_square (w : f ≫ g = g₀ ≫ f') {v : Fin n → (Y ⟶ B)} {v' : Fin n → (Y' ⟶ B)}
    {v₀ : Fin n → (Y₀ ⟶ B)} {v₀' : Fin n → (Y₀' ⟶ B)} (h₁ : f ≫ p = p₀) (h₁' : ∀ j, f ≫ v j = v₀ j)
    (h₂ : g ≫ p' = p) (h₂' : ∀ j, g ≫ v' j = v j) (h₃ : g₀ ≫ p₀' = p₀)
    (h₃' : ∀ j, g₀ ≫ v₀' j = v₀ j) (h₄ : f' ≫ p' = p₀') (h₄' : ∀ j, f' ≫ v' j = v₀' j)
    (A : sheafColours B) (C : Fin n → sheafColours B) :
    pullProduct h₁ h₁' A C ≫ (colourPullback f).map (pullProduct h₂ h₂' A C) ≫
        eqToHom (colourPullback_obj_comm w (productOfValues p' v' A C)) =
      pullProduct h₃ h₃' A C ≫ (colourPullback g₀).map (pullProduct h₄ h₄' A C) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square w
  refine tensor_square (colourPullback_obj_comm w) he ?_ ?_
  · simp only [eqToHom_map, eqToHom_trans]
  · exact tuple_square (colourPullback_obj_comm w) he _ _ _ _

end SatakeTheory.MainEquivalence

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] {Y Y' Y₀ Y₀' B : Prestack k}
  {V : 𝒱ᵒᵖ ⥤ sheafColours B} {f : Y₀ ⟶ Y} {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} {f' : Y₀' ⟶ Y'}

/-- Products of values pull back along identities of objects. -/
private theorem pullFactors_eq_pullProduct (a : LabelWord x 𝒱)
    {v : Fin (a.length + 1) → (Y ⟶ B)} {v' : Fin (a.length + 1) → (Y' ⟶ B)}
    (h : ∀ j, g ≫ v' j = v j)
    {τ : ∀ j, V ⋙ colourPullback (v j) ⟶ (V ⋙ colourPullback (v' j)) ⋙ colourPullback g}
    (hτ : ∀ j A, (τ j).app A = eqToHom (colourPullback_obj_of_comp (h j) (V.obj A))) :
    a.pullFactors (colourPullback g) τ =
      pullProduct (h 0) (fun j => h j.succ) (V.obj (op a.labels.1)) fun j =>
        V.obj (op (a.labels.2 j)) :=
  tensorHom_tupleMap_congr (colourPullback g) (hτ 0 _) fun j => hτ j.succ _

variable [MonoidalCategory 𝒱] [V.Monoidal]

/-- **The maps of values pull back.** -/
theorem Hom.mapValues_comp_pullProduct {a b : LabelWord x 𝒱} (i : a.Hom b)
    {v : Fin (a.length + 1) → (Y ⟶ B)} {v' : Fin (a.length + 1) → (Y' ⟶ B)}
    (h : ∀ j, g ≫ v' j = v j) :
    i.mapValues (V := V) v ≫ pullProduct (h 0) (fun j => h j.succ) _ _ =
      pullProduct (h (i.labelMap 0)) (fun j => h (i.labelMap j.succ)) _ _ ≫
        (colourPullback g).map (i.mapValues v') := by
  choose e he he' using fun j => exists_colourPullback_comp_monoidal (h j)
  let τ (j) : V ⋙ colourPullback (v j) ⟶ (V ⋙ colourPullback (v' j)) ⋙ colourPullback g :=
    Functor.whiskerLeft V (e j)
  have hτ : ∀ j, NatTrans.IsMonoidal (τ j) := fun j => isMonoidal_whiskerLeft V (e j)
  have h' := i.mapFactors_comp_pullFactors (colourPullback g) τ
  rw [a.pullFactors_eq_pullProduct h fun j A => he' j (V.obj A),
    b.pullFactors_eq_pullProduct (fun j => h (i.labelMap j)) fun j A =>
      he' (i.labelMap j) (V.obj A)] at h'
  exact h'

/-- **The maps of values pull back along squares.** -/
theorem Hom.pullValues_comp_pullProduct (w : f ≫ g = g₀ ≫ f') {a b : LabelWord x 𝒱} (i : a.Hom b)
    {v : Fin (a.length + 1) → (Y ⟶ B)} {v' : Fin (b.length + 1) → (Y' ⟶ B)}
    {v₀ : Fin (a.length + 1) → (Y₀ ⟶ B)} {v₀' : Fin (b.length + 1) → (Y₀' ⟶ B)}
    (h : ∀ j, g ≫ v' j = v (i.labelMap j)) (h₀ : ∀ j, g₀ ≫ v₀' j = v₀ (i.labelMap j))
    (hf : ∀ j, f ≫ v j = v₀ j) (hf' : ∀ j, f' ≫ v' j = v₀' j) :
    i.pullValues (V := V) h₀ ≫ pullProduct (hf 0) (fun j => hf j.succ) _ _ =
      (colourPullback g₀).map (pullProduct (hf' 0) (fun j => hf' j.succ) _ _) ≫
        eqToHom (colourPullback_obj_comm w _).symm ≫ (colourPullback f).map (i.pullValues h) :=
  inv_comp_square _ _ (by simp) (pullProduct_square w _ _ _ _ _ _ _ _ _ _)
    (i.mapValues_comp_pullProduct hf)

/-- **A further factor of the label at `x`** gives a further value. -/
def mulValues (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal] (K : 𝒱) (a : LabelWord x 𝒱)
    (v : Fin (a.length + 1) → (Y ⟶ B)) :
    (colourPullback (v 0)).obj (V.obj (op K)) ⊗ a.valuesAt V v ⟶
      valuesAt (x := x) V { a with labels := (K ⊗ a.labels.1, a.labels.2) } v :=
  a.mulFactors K fun j => V ⋙ colourPullback (v j)

instance isIso_mulValues (K : 𝒱) (a : LabelWord x 𝒱) (v : Fin (a.length + 1) → (Y ⟶ B)) :
    IsIso (a.mulValues V K v) :=
  inferInstanceAs
    (IsIso ((α_ _ _ _).inv ≫ μ (V ⋙ colourPullback (v 0)) (op K) (op a.labels.1) ▷ _))

/-- Further values pull back. -/
theorem mulValues_comp_pullProduct (K : 𝒱) (a : LabelWord x 𝒱) {v : Fin (a.length + 1) → (Y ⟶ B)}
    {v' : Fin (a.length + 1) → (Y' ⟶ B)} (h : ∀ j, g ≫ v' j = v j) :
    a.mulValues V K v ≫ pullProduct (h 0) (fun j => h j.succ) (V.obj (op (K ⊗ a.labels.1)))
        (fun j => V.obj (op (a.labels.2 j))) =
      (eqToHom (colourPullback_obj_of_comp (h 0) (V.obj (op K))) ⊗ₘ
        pullProduct (h 0) (fun j => h j.succ) (V.obj (op a.labels.1)) fun j =>
          V.obj (op (a.labels.2 j))) ≫ μ (colourPullback g) _ _ ≫
            (colourPullback g).map (a.mulValues V K v') := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_comp_monoidal (h 0)
  have h' := (isMonoidal_whiskerLeft V e).tensor (op K) (op a.labels.1)
  rw [comp_μ (V ⋙ colourPullback (v' 0)) (colourPullback g), Functor.whiskerLeft_app,
    Functor.whiskerLeft_app, Functor.whiskerLeft_app, he, he, he] at h'
  exact (joinFactors_comp_μ (colourPullback g) h' _).trans (Category.assoc _ _ _)

/-- **Further values commute with maps of words.** -/
theorem Hom.pullValues_mul (K : 𝒱) {a b : LabelWord x 𝒱} (i : a.Hom b)
    {v : Fin (a.length + 1) → (Y ⟶ B)} {v' : Fin (b.length + 1) → (Y' ⟶ B)}
    (h : ∀ j, g ≫ v' j = v (i.labelMap j)) (h' : ∀ j, g ≫ v' j = v ((i.mul K).labelMap j)) :
    (colourPullback g).map (b.mulValues V K v') ≫ (i.mul K).pullValues h' =
      δ (colourPullback g) _ _ ≫
        (eqToHom (colourPullback_obj_of_comp (h 0) (V.obj (op K))).symm ⊗ₘ i.pullValues h) ≫
          a.mulValues V K v := by
  have key (φ) (e : φ = i.labelMap)
      (m : productOfValues (v (φ 0)) (fun j => v (φ j.succ)) (V.obj (op (K ⊗ b.labels.1)))
        (fun j => V.obj (op (b.labels.2 j))) ⟶
          valuesAt (x := x) V { a with labels := (K ⊗ a.labels.1, a.labels.2) } v)
      (h' : ∀ j, g ≫ v' j = v (φ j))
      (hm : (colourPullback (v 0)).obj (V.obj (op K)) ◁ i.mapValues v ≫ a.mulValues V K v =
        b.mulValues V K (fun j => v (i.labelMap j)) ≫ eqToHom (by rw [e]) ≫ m) :
      (colourPullback g).map (b.mulValues V K v') ≫
          inv (pullProduct (h' 0) (fun j => h' j.succ) (V.obj (op (K ⊗ b.labels.1)))
            (fun j => V.obj (op (b.labels.2 j)))) ≫ m =
        δ (colourPullback g) _ _ ≫
          (eqToHom (colourPullback_obj_of_comp (h 0) (V.obj (op K))).symm ⊗ₘ i.pullValues h) ≫
            a.mulValues V K v := by
    subst e
    rw [eqToHom_refl, Category.id_comp] at hm
    exact map_comp_inv_comp (colourPullback g) (by simp) (b.mulValues_comp_pullProduct K h) hm
  exact key _ (i.labelMap_mul K) _ h' (i.mapFactors_mul K fun j => V ⋙ colourPullback (v j))

end MainEquivalence.LabelWord

end
