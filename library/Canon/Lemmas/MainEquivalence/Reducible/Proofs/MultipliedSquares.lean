import Canon.Lemmas.MainEquivalence.Reducible.FactorMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedWords

/-!
# Words absorb values naturally

The product of a word of labels with the value at `x` of one more label is the word in which the
label at `x` is multiplied with it.  This is natural for maps of labels and commutes with
neighbouring labels that change places, labels that move and labels that come together.

## Main results

* `SatakeTheory.MainEquivalence.multiplyWord_naturality`: maps of labels.
* `SatakeTheory.MainEquivalence.multiplyWord_exchange`: neighbouring labels change places.
* `SatakeTheory.MainEquivalence.multiplyWord_move`: a label moves.
* `SatakeTheory.MainEquivalence.multiplyWord_join`: two labels come together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

/-- Products of values, in a triangle of monoidal functors. -/
private theorem tensorHom_comp_map_values {𝒱 ℬ 𝒴 𝒴' : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
    [Category* ℬ] [MonoidalCategory ℬ] [Category* 𝒴] [MonoidalCategory 𝒴] [Category* 𝒴']
    [MonoidalCategory 𝒴'] (V : 𝒱 ⥤ ℬ) [V.LaxMonoidal] {H : ℬ ⥤ 𝒴} {H' : ℬ ⥤ 𝒴'} {F : 𝒴 ⥤ 𝒴'}
    [H.LaxMonoidal] [H'.LaxMonoidal] [F.LaxMonoidal] {e : H' ⟶ H ⋙ F} [NatTrans.IsMonoidal e]
    {L U : 𝒱} {a : 𝒴} {a' : 𝒴'} {j : a ⟶ H.obj (V.obj L)} {j' : a' ⟶ H'.obj (V.obj L)}
    {t : a' ⟶ F.obj a} (h : t ≫ F.map j = j' ≫ e.app (V.obj L)) :
    (t ⊗ₘ e.app (V.obj U)) ≫ μ F a (H.obj (V.obj U)) ≫ F.map (j ▷ _ ≫ μ (V ⋙ H) L U) =
      (j' ▷ _ ≫ μ (V ⋙ H') L U) ≫ e.app (V.obj (L ⊗ U)) := by
  have he := NatTrans.IsMonoidal.tensor (τ := e) (V.obj L) (V.obj U)
  have hn := e.naturality (μ V L U)
  dsimp only [Functor.comp_obj, Functor.comp_map] at he hn
  rw [comp_μ] at he
  have h' : (t ⊗ₘ e.app (V.obj U)) ≫ F.map j ▷ F.obj (H.obj (V.obj U)) =
      j' ▷ H'.obj (V.obj U) ≫ (e.app (V.obj L) ⊗ₘ e.app (V.obj U)) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h]
    simp
  rw [comp_μ, comp_μ, F.map_comp, F.map_comp, ← μ_natural_left_assoc, reassoc_of% h',
    ← reassoc_of% he, ← hn]
  simp only [Category.assoc]
  rfl

section Values

variable {k : Type u} [Field k] [CharZero k] {Y Y' T B : Prestack k} {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] {p : Y ⟶ T} {q : T ⟶ B} {v : Y ⟶ B}
  (h : p ≫ q = v)

/-- The product of the values of two labels. -/
def multiplyValue (L U : 𝒱) :
    (colourPullback p).obj ((colourPullback q).obj (V.obj L)) ⊗ (V ⋙ colourPullback v).obj U ⟶
      (V ⋙ colourPullback v).obj (L ⊗ U) :=
  eqToHom (colourPullback_obj_of_comp h (V.obj L)).symm ▷ _ ≫ μ (V ⋙ colourPullback v) L U

instance (L U : 𝒱) : IsIso (multiplyValue V h L U) :=
  inferInstanceAs (IsIso (eqToHom _ ▷ _ ≫ μ (V ⋙ colourPullback v) L U))

theorem multiplyValue_naturality (L : 𝒱) {U U' : 𝒱} (u : U ⟶ U') :
    _ ◁ (V ⋙ colourPullback v).map u ≫ multiplyValue V h L U' =
      multiplyValue V h L U ≫ (V ⋙ colourPullback v).map (L ◁ u) := by
  rw [multiplyValue, multiplyValue, Category.assoc, ← μ_natural_right, whisker_exchange_assoc]
  rfl

/-- Products of values are associative. -/
theorem multiplyValue_associator (L U W : 𝒱) :
    (multiplyValue V h L (U ⊗ W) ≫ (V ⋙ colourPullback v).map (α_ L U W).inv) ≫
      δ (V ⋙ colourPullback v) (L ⊗ U) W = _ ◁ δ (V ⋙ colourPullback v) U W ≫
        mapWithFactor (multiplyValue V h L U) ((V ⋙ colourPullback v).obj W) :=
  map_associator_comp_δ (V ⋙ colourPullback v) _ U W

/-- Products of values restrict. -/
theorem multiplyValue_restrict {f : Y' ⟶ Y} {p' : Y' ⟶ T} {v' : Y' ⟶ B} (h' : p' ≫ q = v')
    (hp : f ≫ p = p') (hv : f ≫ v = v') (L U : 𝒱) :
    (eqToHom (colourPullback_obj_of_comp hp ((colourPullback q).obj (V.obj L))) ⊗ₘ
      eqToHom (colourPullback_obj_of_comp hv (V.obj U))) ≫ μ (colourPullback f) _ _ ≫
        (colourPullback f).map (multiplyValue V h L U) =
      multiplyValue V h' L U ≫ eqToHom (colourPullback_obj_of_comp hv (V.obj (L ⊗ U))) := by
  obtain ⟨e, _, he⟩ := _root_.MainEquivalence.exists_colourPullback_iso_of_comp hv
  have he' (M : sheafColours B) : e.inv.app M = eqToHom (colourPullback_obj_of_comp hv M) := by
    rw [← cancel_epi (e.hom.app M), Iso.hom_inv_id_app, he]
    simp
  rw [← he', ← he']
  refine tensorHom_comp_map_values V (e := e.inv) ?_
  rw [he', eqToHom_map, eqToHom_trans, eqToHom_trans]

end Values

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] (E : 𝒲 ⥤ 𝒱) {m n : ℕ}
  {f : pointTuples X m ⟶ pointTuples X n} (L U : 𝒱)

/-- The products of values at the points of a tuple in moving labels. -/
abbrev tupleOfValues (W : Fin n → 𝒲) : sheafColours (prod (localSystems X B) (pointTuples X n)) :=
  tensorTuple fun j => (colourPullback (universalValue X B j)).obj (V.obj (E.obj (W j)))

/-- The value at `x` in a label. -/
abbrev labelAtPoint (n : ℕ) : 𝒱 ⥤ sheafColours (prod (localSystems X B) (pointTuples X n)) :=
  V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)

variable (B) in
/-- Pullback along a map between the tuples of points. -/
abbrev pullTupleMap (f : pointTuples X m ⟶ pointTuples X n) :
    sheafColours (prod (localSystems X B) (pointTuples X n)) ⥤
      sheafColours (prod (localSystems X B) (pointTuples X m)) :=
  colourPullback (prod.map (𝟙 (localSystems X B)) f)

/-- The product of values in labels with one more value at `x`. -/
def multiplyLabels (W : Fin n → 𝒲) :
    (colourPullback (prod.fst (localSystems X B) (pointTuples X n))).obj
      ((colourPullback (evaluationAt x B)).obj (V.obj L)) ⊗ (wordValues x V E n).obj (U, W) ⟶
        (wordValues x V E n).obj (L ⊗ U, W) :=
  mapWithFactor (multiplyValue V (p := prod.fst (localSystems X B) (pointTuples X n)) rfl L U)
    (tupleOfValues V E W)

instance (W : Fin n → 𝒲) : IsIso (multiplyLabels x V E L U W) :=
  inferInstanceAs (IsIso (mapWithFactor
    (multiplyValue V (p := prod.fst (localSystems X B) (pointTuples X n)) rfl L U)
      (tupleOfValues V E W)))

theorem multiplyLabels_naturality {U U' : 𝒱} (u : U ⟶ U') {W W' : Fin n → 𝒲} (w : W ⟶ W') :
    _ ◁ (wordValues x V E n).map (Prod.mkHom u w) ≫ multiplyLabels x V E L U' W' =
      multiplyLabels x V E L U W ≫ (wordValues x V E n).map (Prod.mkHom (L ◁ u) w) :=
  mapWithFactor_naturality (multiplyValue_naturality V
    (p := prod.fst (localSystems X B) (pointTuples X n)) rfl L u)
      (tensorTupleMap fun j => (E ⋙ V ⋙ colourPullback (universalValue X B j)).map (w j))

theorem multiplyLabels_comp_map {U' : 𝒱} (u : L ⊗ U ⟶ U') (W : Fin n → 𝒲)
    {M : sheafColours (prod (localSystems X B) (pointTuples X n))}
    (g : (wordValues x V E n).obj (U', W) ⟶ M) :
    mapWithFactor (multiplyValue V (p := prod.fst (localSystems X B) (pointTuples X n)) rfl L U ≫
      (labelAtPoint x V n).map u) (tupleOfValues V E W) ≫ g =
        multiplyLabels x V E L U W ≫ (wordValues x V E n).map (Prod.mkHom u (𝟙 W)) ≫ g := by
  have h : (Functor.pi (fun j => E ⋙ V ⋙ colourPullback (universalValue X B j)) ⋙
      tensorTuples _ n).map (𝟙 W) = 𝟙 (tupleOfValues V E W) := CategoryTheory.Functor.map_id _ _
  exact mapWithFactor_comp _ _ h g

section Squares

variable {W : Fin m → 𝒲} {W' : Fin n → 𝒲}

/-- Products of values with one more value, with a map between the tuples of points. -/
theorem tensor_comp_multiplyLabels
    (ψ : tupleOfValues V E W ⟶ (pullTupleMap B f).obj (tupleOfValues V E W')) :
    (eqToHom (colourPullback_obj_of_comp (prodMap_id_fst (localSystems X B) f) _) ⊗ₘ
      (fixedValue x V f U ⊗ₘ ψ) ≫ μ (pullTupleMap B f) _ _) ≫ μ (pullTupleMap B f) _ _ ≫
        (pullTupleMap B f).map (multiplyLabels x V E L U W') = multiplyLabels x V E L U W ≫
          (fixedValue x V f (L ⊗ U) ⊗ₘ ψ) ≫ μ (pullTupleMap B f) _ _ :=
  mapWithFactor_functor _ (multiplyValue_restrict V rfl rfl (prodMap_id_fst _ f)
    (by rw [← Category.assoc, prod.map_fst, Category.comp_id]) L U) ψ

/-- The same if the value at `x` splits. -/
theorem split_comp_multiplyLabels (W₀ : 𝒱) (ψ : (labelAtPoint x V m).obj W₀ ⊗ tupleOfValues V E W ⟶
      (pullTupleMap B f).obj (tupleOfValues V E W')) :
    (eqToHom (colourPullback_obj_of_comp (prodMap_id_fst (localSystems X B) f) _) ⊗ₘ
      δ (labelAtPoint x V m) U W₀ ▷ _ ≫ (α_ _ _ _).hom ≫ (fixedValue x V f U ⊗ₘ ψ) ≫
        μ (pullTupleMap B f) _ _) ≫ μ (pullTupleMap B f) _ _ ≫
          (pullTupleMap B f).map (multiplyLabels x V E L U W') =
      multiplyLabels x V E L (U ⊗ W₀) W ≫
        (wordValues x V E m).map (Prod.mkHom (α_ L U W₀).inv (𝟙 W)) ≫
          δ (labelAtPoint x V m) (L ⊗ U) W₀ ▷ _ ≫ (α_ _ _ _).hom ≫
            (fixedValue x V f (L ⊗ U) ⊗ₘ ψ) ≫ μ (pullTupleMap B f) _ _ := by
  have h := mapWithFactor_functor_split (pullTupleMap B f)
    (multiplyValue_restrict V rfl rfl (prodMap_id_fst _ f)
      (by rw [← Category.assoc, prod.map_fst, Category.comp_id]) L U)
        (multiplyValue_associator V rfl L U W₀) ψ
  exact h.trans (multiplyLabels_comp_map x V E L (U ⊗ W₀) (α_ L U W₀).inv W _)

end Squares

variable (W₀ : 𝒲)

/-- A label that moves, with one more value. -/
theorem moveValues_comp_multiplyLabels {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (W : Fin n → 𝒲) :
    (eqToHom (colourPullback_obj_of_comp (prodMap_id_fst (localSystems X B) f) _) ⊗ₘ
      moveValues V E h₀ hf U W₀ W) ≫ μ (pullTupleMap B f) _ _ ≫
        (pullTupleMap B f).map (multiplyLabels x V E L U (Fin.cons W₀ W)) =
      multiplyLabels x V E L (U ⊗ E.obj W₀) W ≫
        (wordValues x V E n).map (Prod.mkHom (α_ L U (E.obj W₀)).inv (𝟙 W)) ≫
          moveValues V E h₀ hf (L ⊗ U) W₀ W :=
  split_comp_multiplyLabels x V E L U (W := W) (W' := Fin.cons W₀ W) (E.obj W₀) _

/-- Labels that come together, with one more value. -/
theorem joinValues_comp_multiplyLabels [MonoidalCategory 𝒲] [E.Monoidal]
    {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (W : Fin (n + 1) → 𝒲) :
    (eqToHom (colourPullback_obj_of_comp (prodMap_id_fst (localSystems X B) f) _) ⊗ₘ
      joinValues x V E h₀ hf U W₀ W) ≫ μ (pullTupleMap B f) _ _ ≫
        (pullTupleMap B f).map (multiplyLabels x V E (n := n + 2) L U (Fin.cons W₀ W)) =
      multiplyLabels x V E (n := n + 1) L U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ≫
        joinValues x V E h₀ hf (L ⊗ U) W₀ W :=
  tensor_comp_multiplyLabels x V E (m := n + 1) (n := n + 2) (f := f) L U
    (W := Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) (W' := Fin.cons W₀ W) _

/-- A map before a product of maps. -/
private theorem tensorHom_comp_of_eq_id {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    {a b c t s M : 𝒜} (m : a ⟶ b) {θ : t ⟶ t} (h : θ = 𝟙 t) (φ : b ⟶ c) (e : t ⟶ s)
    (g : c ⊗ s ⟶ M) : (m ⊗ₘ θ) ≫ (φ ⊗ₘ e) ≫ g = (m ≫ φ ⊗ₘ e) ≫ g := by
  rw [h, tensorHom_comp_tensorHom_assoc, Category.id_comp]

variable [IsProper X.hom]

theorem map_comp_integralMap {T : Prestack k} {ι κ : Type u} [Fintype ι] [Fintype κ]
    {f : tuplesDeRham X κ ⟶ tuplesDeRham X ι} {D D₁ : sheafColours (prod T (tuplesDeRham X κ))}
    {C : sheafColours (prod T (tuplesDeRham X ι))} (c : D₁ ⟶ D)
    (φ : D ⟶ (colourPullback (prod.map (𝟙 T) f)).obj C) :
    (integrate X T κ).map c ≫ integralMap f φ = integralMap f (c ≫ φ) := by
  unfold integralMap
  rw [← Adjunction.homEquiv_naturality_left_symm, Category.assoc]

omit [MonoidalCategory 𝒱] [V.Monoidal] in
theorem map_labels_comp_wordMap {K K' : 𝒱 × (Fin m → 𝒲)} {K₁ : 𝒱 × (Fin n → 𝒲)} (a : K' ⟶ K)
    (φ : (wordValues x V E m).obj K ⟶ (pullTupleMap B f).obj ((wordValues x V E n).obj K₁))
    (P : sheafColours (pointTuples X n)) :
    (labelWords x V E m).map (Prod.mkHom a (𝟙 ((colourPullback f).obj P))) ≫ wordMap φ P =
      wordMap ((wordValues x V E m).map a ≫ φ) P :=
  (map_comp_integralMap _ _).trans (congrArg (integralMap f) (tensorHom_comp_of_eq_id _
    (CategoryTheory.Functor.map_id (colourPullback (prod.snd _ _)) ((colourPullback f).obj P))
      _ _ _))

/-- A map before a product with two factors more. -/
private theorem whiskerRight_comp_eq {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] {a a' b b' : 𝒜}
    (e : a ⟶ a') (m : a' ⊗ b ⟶ b') (t q : 𝒜) : e ▷ ((b ⊗ t) ⊗ q) ≫ (α_ a' (b ⊗ t) q).inv ≫
      ((α_ a' b t).inv ≫ m ▷ t) ▷ q = mapWithFactor (mapWithFactor (e ▷ b ≫ m) t) q := by
  simp [mapWithFactor]

theorem multiplyWord_hom (W : Fin n → 𝒲) (P : sheafColours (pointTuples X n)) :
    (multiplyWord x V E L U W P).hom = multiplyIntegral
      (mapWithFactor (multiplyLabels x V E L U W) ((colourPullback (prod.snd _ _)).obj P)) :=
  congrArg multiplyIntegral (whiskerRight_comp_eq _ _ _ _)

theorem multiplyWord_naturality {U U' : 𝒱} (u : U ⟶ U') {W W' : Fin n → 𝒲} (w : W ⟶ W')
    {P P' : sheafColours (pointTuples X n)} (g : P ⟶ P') :
    _ ◁ (labelWords x V E n).map (Prod.mkHom (Prod.mkHom u w) g) ≫
        (multiplyWord x V E L U' W' P').hom = (multiplyWord x V E L U W P).hom ≫
          (labelWords x V E n).map (Prod.mkHom (Prod.mkHom (L ◁ u) w) g) := by
  rw [multiplyWord_hom, multiplyWord_hom]
  exact (map_comp_multiplyIntegral _ _).trans ((congrArg multiplyIntegral
    (mapWithFactor_naturality (multiplyLabels_naturality x V E L u w)
      ((colourPullback (prod.snd _ _)).map g))).trans (multiplyIntegral_comp_map _ _).symm)

/-- Products with values commute with maps of words. -/
theorem wordMap_comp_multiplyWord {L U U' : 𝒱} {W : Fin m → 𝒲} {W' : Fin n → 𝒲}
    {φ : (wordValues x V E m).obj (U, W) ⟶
      (pullTupleMap B f).obj ((wordValues x V E n).obj (U', W'))}
    {φ' : (wordValues x V E m).obj (L ⊗ U, W) ⟶
      (pullTupleMap B f).obj ((wordValues x V E n).obj (L ⊗ U', W'))}
    (h : (eqToHom (colourPullback_obj_of_comp (prodMap_id_fst (localSystems X B) f) _) ⊗ₘ φ) ≫
      μ (pullTupleMap B f) _ _ ≫ (pullTupleMap B f).map (multiplyLabels x V E L U' W') =
        multiplyLabels x V E L U W ≫ φ') (P : sheafColours (pointTuples X n)) :
    _ ◁ wordMap φ P ≫ (multiplyWord x V E L U' W' P).hom =
      (multiplyWord x V E L U W _).hom ≫ wordMap φ' P := by
  rw [multiplyWord_hom, multiplyWord_hom]
  exact integralMap_comp_multiplyIntegral
    ((Category.assoc _ _ _).trans (mapWithFactor_functor (pullTupleMap B f) h _))

theorem multiplyWord_exchange (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (W : Fin (n + 1) → 𝒲)
    (P : sheafColours (pointTuples X (n + 1))) :
    _ ◁ wordMap (exchangeValues x V E i hs U W) P ≫ (multiplyWord x V E L U _ P).hom =
      (multiplyWord x V E L U W _).hom ≫ wordMap (exchangeValues x V E i hs (L ⊗ U) W) P :=
  wordMap_comp_multiplyWord x V E (tensor_comp_multiplyLabels x V E L U _) P

theorem multiplyWord_move {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (W : Fin n → 𝒲)
    (P : sheafColours (pointTuples X (n + 1))) :
    _ ◁ wordMap (moveValues V E h₀ hf U W₀ W) P ≫ (multiplyWord x V E L U _ P).hom =
      (multiplyWord x V E L (U ⊗ E.obj W₀) W _).hom ≫
        (labelWords x V E n).map (Prod.mkHom (Prod.mkHom (α_ L U (E.obj W₀)).inv (𝟙 W)) (𝟙 _)) ≫
          wordMap (moveValues V E h₀ hf (L ⊗ U) W₀ W) P := by
  rw [map_labels_comp_wordMap]
  exact wordMap_comp_multiplyWord x V E (moveValues_comp_multiplyLabels x V E L U W₀ h₀ hf W) P

theorem multiplyWord_join [MonoidalCategory 𝒲] [E.Monoidal]
    {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (W : Fin (n + 1) → 𝒲)
    (P : sheafColours (pointTuples X (n + 2))) :
    _ ◁ wordMap (joinValues x V E h₀ hf U W₀ W) P ≫
        (multiplyWord x V E (n := n + 2) L U _ P).hom =
      (multiplyWord x V E (n := n + 1) L U _ _).hom ≫
        wordMap (joinValues x V E h₀ hf (L ⊗ U) W₀ W) P :=
  wordMap_comp_multiplyWord x V E (n := n + 2)
    (joinValues_comp_multiplyLabels x V E L U W₀ h₀ hf W) P

end SatakeTheory.MainEquivalence

end
