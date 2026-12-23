import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps

/-!
# Monoidal transformations of labels

Let labels at a point of a curve map to other labels, with a monoidal transformation of their
values, and likewise the labels that move.  Then words of labels map to words of the others, and
these maps commute with the exchange of neighbouring labels, with labels that move and with labels
that come together.

## Main definitions and results

* `SatakeTheory.MainEquivalence.mapValues`: the maps of values.
* `SatakeTheory.MainEquivalence.mapWords`: the maps of words.
* `SatakeTheory.MainEquivalence.mapWords_exchange`: neighbouring labels change places.
* `SatakeTheory.MainEquivalence.mapWords_move`: a label moves.
* `SatakeTheory.MainEquivalence.mapWords_join`: two labels come together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal NatTrans.IsMonoidal

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section General

variable {𝒱 𝒱' 𝒲 C D : Type*} [Category* 𝒱] [Category* 𝒱'] [Category* 𝒲] [Category* C]
  [Category* D]

/-- Composites of squares. -/
private theorem comp_square {K L M N K' L' M' N' : C} {s : K ⟶ K'} {p : K ⟶ L} {q : L ⟶ M}
    {m : M ⟶ M'} {z : M ⟶ N} {p' : K' ⟶ L'} {q' : L' ⟶ M'} {z' : M' ⟶ N'} {w : N ⟶ N'}
    (h₁ : s ≫ p' ≫ q' = (p ≫ q) ≫ m) (h₂ : m ≫ z' = z ≫ w) :
    s ≫ p' ≫ q' ≫ z' = (p ≫ q ≫ z) ≫ w := by
  rw [← Category.assoc p', ← Category.assoc s, h₁, Category.assoc, h₂]
  simp only [Category.assoc]

variable [MonoidalCategory C]

/-- Products of squares under a functor. -/
theorem map_tensor_square (F : C ⥤ D) {A A' M M' Y Z : C} {c : A ⟶ A'} {a' : A' ⟶ M'} {a : A ⟶ M}
    {d : M ⟶ M'} (h : c ≫ a' = a ≫ d) (g : Y ⟶ Z) :
    F.map (c ⊗ₘ g) ≫ F.map (a' ⊗ₘ 𝟙 Z) = F.map (a ⊗ₘ 𝟙 Y) ≫ F.map (d ⊗ₘ g) := by
  rw [← F.map_comp, ← F.map_comp, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.comp_id, Category.id_comp]

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒱'] [MonoidalCategory D]
  {V : 𝒱 ⥤ C} [V.Monoidal] {V' : 𝒱' ⥤ C} [V'.Monoidal] {J : 𝒱 ⥤ 𝒱'} [J.Monoidal] (τ : V ⟶ J ⋙ V')
  [NatTrans.IsMonoidal τ] (P : C ⥤ D) [P.Monoidal]

/-- Values in a product of labels split. -/
theorem map_splitLabels {U U₀ : 𝒱} {U' U₀' : 𝒱'} (u : J.obj U ⟶ U') (u₀ : J.obj U₀ ⟶ U₀') :
    P.map (τ.app (U ⊗ U₀) ≫ V'.map (δ J U U₀ ≫ (u ⊗ₘ u₀))) ≫ δ (V' ⋙ P) U' U₀' =
      δ (V ⋙ P) U U₀ ≫ (P.map (τ.app U ≫ V'.map u) ⊗ₘ P.map (τ.app U₀ ≫ V'.map u₀)) := by
  have h := app_tensor_comp_δ τ U U₀
  rw [comp_δ] at h
  rw [comp_δ, comp_δ, Category.assoc, δ_natural, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (P.map · ≫ _) ?_
  rw [Functor.map_comp, Category.assoc, Category.assoc, ← δ_natural, reassoc_of% h,
    tensorHom_comp_tensorHom]

/-- Values in a product of labels split, with a map of the second label. -/
theorem map_splitLabel (U : 𝒱) {U₀ : 𝒱} {U₀' : 𝒱'} (u₀ : J.obj U₀ ⟶ U₀') :
    (P.map (τ.app (U ⊗ U₀)) ≫ P.map (V'.map (δ J U U₀ ≫ J.obj U ◁ u₀))) ≫
        δ (V' ⋙ P) (J.obj U) U₀' =
      δ (V ⋙ P) U U₀ ≫ (P.map (τ.app U) ⊗ₘ P.map (τ.app U₀ ≫ V'.map u₀)) := by
  have h := map_splitLabels τ P (𝟙 (J.obj U)) u₀
  rw [id_tensorHom, V'.map_id, P.map_comp] at h
  exact h.trans (congrArg (fun a => _ ≫ (P.map a ⊗ₘ _)) (Category.comp_id _))

/-- Values in a product of labels that move split. -/
theorem map_splitMoving [MonoidalCategory 𝒲] {E : 𝒲 ⥤ 𝒱} [E.Monoidal] {E' : 𝒲 ⥤ 𝒱'} [E'.Monoidal]
    (p : E ⋙ J ⟶ E') [NatTrans.IsMonoidal p] (W₀ W₁ : 𝒲) :
    P.map (τ.app (E.obj (W₀ ⊗ W₁)) ≫ V'.map (p.app (W₀ ⊗ W₁))) ≫ δ (E' ⋙ V' ⋙ P) W₀ W₁ =
      δ (E ⋙ V ⋙ P) W₀ W₁ ≫ (P.map (τ.app (E.obj W₀) ≫ V'.map (p.app W₀)) ⊗ₘ
        P.map (τ.app (E.obj W₁) ≫ V'.map (p.app W₁))) := by
  have h := app_tensor_comp_δ p W₀ W₁
  rw [comp_δ, Category.assoc] at h
  rw [comp_δ E' (V' ⋙ P), comp_δ E (V ⋙ P), Category.assoc, ← map_splitLabels, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ _) ((P.map_comp _ _).symm.trans ((congrArg P.map ?_).trans (P.map_comp _ _)))
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, τ.naturality_assoc]
  rfl

end General

section Values

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {B : Prestack k} {𝒱 𝒱' 𝒲 : Type*} [Category* 𝒱] [Category* 𝒱']
  [Category* 𝒲] {V : 𝒱 ⥤ sheafColours B} {V' : 𝒱' ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱} {E' : 𝒲 ⥤ 𝒱'}
  {J : 𝒱 ⥤ 𝒱'} (τ : V ⟶ J ⋙ V') (p : E ⋙ J ⟶ E')

/-- **Maps of labels give maps of values**, at `x` and at the points of a tuple. -/
def mapValues {n : ℕ} (U : 𝒱) (W : Fin n → 𝒲) :
    (wordValues x V E n).obj (U, W) ⟶ (wordValues x V' E' n).obj (J.obj U, W) :=
  (colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map (τ.app U) ⊗ₘ tensorTupleMap fun j =>
    (colourPullback (universalValue X B j)).map (τ.app (E.obj (W j)) ≫ V'.map (p.app (W j)))

/-- Maps of values are natural. -/
theorem mapValues_naturality {n : ℕ} {U U' : 𝒱} (u : U ⟶ U') {W W' : Fin n → 𝒲} (w : W ⟶ W') :
    (wordValues x V E n).map (Prod.mkHom u w) ≫ mapValues x τ p U' W' =
      mapValues x τ p U W ≫ (wordValues x V' E' n).map (Prod.mkHom (J.map u) w) := by
  have h (P : prod (localSystems X B) (pointTuples X n) ⟶ B) {M N M' N' : sheafColours B}
      {a : M ⟶ N} {b : N ⟶ N'} {c : M ⟶ M'} {d : M' ⟶ N'} (h : a ≫ b = c ≫ d) :
      (colourPullback P).map a ≫ (colourPullback P).map b =
        (colourPullback P).map c ≫ (colourPullback P).map d := by
    rw [← Functor.map_comp, h, Functor.map_comp]
  refine (tensorHom_comp_tensorHom _ _ _ _).trans (Eq.trans ?_
    (tensorHom_comp_tensorHom _ _ _ _).symm)
  refine congrArg₂ (· ⊗ₘ ·) (h _ (τ.naturality u)) ?_
  exact ((tensorTuples _ n).map_comp _ _).symm.trans ((congrArg (tensorTuples _ n).map (funext
    fun j => h _ ((Functor.whiskerLeft E τ ≫ Functor.whiskerRight p V').naturality (w j)))).trans
      ((tensorTuples _ n).map_comp _ _))

omit τ p in
/-- Maps of the values at `x` do not depend on the points of a tuple. -/
theorem map_fixedValue {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n} {U : 𝒱} {U' : 𝒱'}
    (a : V.obj U ⟶ V'.obj U') :
    (colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map a ≫ fixedValue x V' f U' =
      fixedValue x V f U ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) f)).map
        ((colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map a) :=
  colourPullback_map_eqToHom (by rw [← Category.assoc, prod.map_fst, Category.comp_id]) a

/-- Maps of values commute with the exchange of neighbouring labels. -/
theorem mapValues_exchange {n : ℕ} (i : Fin n)
    {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒲) :
    mapValues x τ p U W ≫ exchangeValues x V' E' i hs (J.obj U) W =
      exchangeValues x V E i hs U W ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) s)).map
        (mapValues x τ p U (W ∘ exchangeIndex i)) := by
  refine tensorHom_comp_μ (colourPullback _) (map_fixedValue x (τ.app U)) ?_
  have h := exchangeFactors_naturality i fun j =>
    (colourPullback (universalValue X B j)).map (τ.app (E.obj (W j)) ≫ V'.map (p.app (W j)))
  have h' := tensorTupleMap_comp_tupleMap (colourPullback (prod.map (𝟙 (localSystems X B)) s))
    fun j => colourPullback_map_eqToHom (prodMap_universalValue (hs j))
      (τ.app (E.obj (W (exchangeIndex i j))) ≫ V'.map (p.app (W (exchangeIndex i j))))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒱'] [V.Monoidal] [V'.Monoidal] [J.Monoidal]
  [NatTrans.IsMonoidal τ]

/-- Maps of values commute with labels that move. -/
theorem mapValues_move {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin n → 𝒲) :
    (mapValues x τ p (U ⊗ E.obj W₀) W ≫ (wordValues x V' E' n).map
        (Prod.mkHom (δ J U (E.obj W₀) ≫ J.obj U ◁ p.app W₀) (𝟙 W))) ≫
          moveValues V' E' h₀ hf (J.obj U) W₀ W =
      moveValues V E h₀ hf U W₀ W ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) f)).map
        (mapValues x τ p (n := n + 1) U (Fin.cons W₀ W)) := by
  let F := colourPullback (prod.map (𝟙 (localSystems X B)) f)
  let P := colourPullback (prod.fst (localSystems X B) (pointTuples X n) ≫ evaluationAt x B)
  let t := tensorTupleMap fun j => (colourPullback (universalValue X B j)).map
    (τ.app (E.obj (W j)) ≫ V'.map (p.app (W j)))
  have h : mapValues x τ p (U ⊗ E.obj W₀) W ≫ (wordValues x V' E' n).map
      (Prod.mkHom (δ J U (E.obj W₀) ≫ J.obj U ◁ p.app W₀) (𝟙 W)) =
        (P.map (τ.app (U ⊗ E.obj W₀)) ≫ P.map (V'.map (δ J U (E.obj W₀) ≫ J.obj U ◁ p.app W₀)) ⊗ₘ
          t) :=
    (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (_ ⊗ₘ ·) ((congrArg (t ≫ ·)
      ((Functor.pi (fun j => E' ⋙ V' ⋙ colourPullback (universalValue X B j)) ⋙
        tensorTuples _ n).map_id W)).trans (Category.comp_id t)))
  have h₁ := tensorHom_comp_associator (map_splitLabel τ P U (p.app W₀)) t
  have h₂ := tensorTupleMap_comp_tupleMap F fun j => colourPullback_map_eqToHom
    (prodMap_universalValue (hf j)) (τ.app (E.obj (W j)) ≫ V'.map (p.app (W j)))
  have h₃ := tensorHom_comp_μ F (colourPullback_map_eqToHom (prodMap_universalValue_of_point h₀)
    (τ.app (E.obj W₀) ≫ V'.map (p.app W₀))) h₂
  exact (congrArg (· ≫ _) h).trans
    (comp_square h₁ (tensorHom_comp_μ F (map_fixedValue x (τ.app U)) h₃))

/-- Maps of values commute with labels that come together. -/
theorem mapValues_join [MonoidalCategory 𝒲] [E.Monoidal] [E'.Monoidal] [NatTrans.IsMonoidal p]
    {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin (n + 1) → 𝒲) :
    mapValues x τ p U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ≫
        joinValues x V' E' h₀ hf (J.obj U) W₀ W =
      joinValues x V E h₀ hf U W₀ W ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) f)).map
        (mapValues x τ p (n := n + 2) U (Fin.cons W₀ W)) := by
  let F := colourPullback (prod.map (𝟙 (localSystems X B)) f)
  have h₁ := tensorHom_comp_associator (map_splitMoving τ
    (colourPullback (universalValue X B (0 : Fin (n + 1)))) p W₀ (W 0))
      (tensorTupleMap fun j : Fin n => (colourPullback (universalValue X B j.succ)).map
        (τ.app (E.obj (W j.succ)) ≫ V'.map (p.app (W j.succ))))
  have h₂ := tensorTupleMap_comp_tupleMap F fun j => colourPullback_map_eqToHom
    (prodMap_universalValue (hf j)) (τ.app (E.obj (W j)) ≫ V'.map (p.app (W j)))
  have h₃ := tensorHom_comp_μ F (colourPullback_map_eqToHom (prodMap_universalValue h₀)
    (τ.app (E.obj W₀) ≫ V'.map (p.app W₀))) h₂
  have h₄ := comp_square h₁ h₃
  exact tensorHom_comp_μ F (map_fixedValue x (τ.app U)) h₄

end Values

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 𝒱' 𝒲 : Type*} [Category* 𝒱] [Category* 𝒱']
  [Category* 𝒲] {V : 𝒱 ⥤ sheafColours B} {V' : 𝒱' ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱} {E' : 𝒲 ⥤ 𝒱'}

/-- Squares of integrals with a map between the tuples of points. -/
theorem integralMap_square {T : Prestack k} {ι κ : Type u} [Fintype ι] [Fintype κ]
    {f : tuplesDeRham X κ ⟶ tuplesDeRham X ι} {A₁ A₂ : sheafColours (prod T (tuplesDeRham X κ))}
    {A₁' A₂' : sheafColours (prod T (tuplesDeRham X ι))} {a : A₁ ⟶ A₂} {b : A₁' ⟶ A₂'}
    {φ₁ : A₁ ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A₁'}
    {φ₂ : A₂ ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A₂'}
    (h : a ≫ φ₂ = φ₁ ≫ (colourPullback (prod.map (𝟙 T) f)).map b)
    (P : sheafColours (tuplesDeRham X ι)) :
    integralMap f ((φ₁ ⊗ₘ eqToHom (colourPullback_obj_eq (prod.map_snd _ _).symm P)) ≫
        μ (colourPullback _) _ _) ≫ (integrate X T ι).map (b ⊗ₘ 𝟙 _) =
      (integrate X T κ).map (a ⊗ₘ 𝟙 _) ≫ integralMap f ((φ₂ ⊗ₘ eqToHom
        (colourPullback_obj_eq (prod.map_snd _ _).symm P)) ≫ μ (colourPullback _) _ _) :=
  (integralMap_naturality (tensorHom_comp_μ (colourPullback _) h ((Category.id_comp _).trans
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm))).symm

/-- Words with a map of the values. -/
def mapWord {n : ℕ} {L : 𝒱 × (Fin n → 𝒲)} {M : 𝒱' × (Fin n → 𝒲)}
    (a : (wordValues x V E n).obj L ⟶ (wordValues x V' E' n).obj M)
    (P : sheafColours (pointTuples X n)) :
    (labelWords x V E n).obj (L, P) ⟶ (labelWords x V' E' n).obj (M, P) :=
  (integrate X (localSystems X B) (ULift.{u} (Fin n))).map (a ⊗ₘ 𝟙 _)

/-- Words with maps of the values are natural. -/
theorem mapWord_naturality {n : ℕ} {L L' : 𝒱 × (Fin n → 𝒲)} {M M' : 𝒱' × (Fin n → 𝒲)}
    {c : L ⟶ L'} {d : M ⟶ M'} {a : (wordValues x V E n).obj L ⟶ (wordValues x V' E' n).obj M}
    {a' : (wordValues x V E n).obj L' ⟶ (wordValues x V' E' n).obj M'}
    (h : (wordValues x V E n).map c ≫ a' = a ≫ (wordValues x V' E' n).map d)
    {P P' : sheafColours (pointTuples X n)} (g : P ⟶ P') :
    (labelWords x V E n).map (Prod.mkHom c g) ≫ mapWord a' P' =
      mapWord a P ≫ (labelWords x V' E' n).map (Prod.mkHom d g) :=
  map_tensor_square (integrate X (localSystems X B) (ULift.{u} (Fin n))) h
    ((colourPullback (prod.snd _ _)).map g)

/-- Words with a composite of maps of values. -/
theorem mapWord_comp {n : ℕ} {L : 𝒱 × (Fin n → 𝒲)} {M M' : 𝒱' × (Fin n → 𝒲)}
    (a : (wordValues x V E n).obj L ⟶ (wordValues x V' E' n).obj M) (d : M ⟶ M')
    (P : sheafColours (pointTuples X n)) :
    mapWord (a ≫ (wordValues x V' E' n).map d) P =
      mapWord a P ≫ (labelWords x V' E' n).map (Prod.mkHom d (𝟙 P)) := by
  have h := mapWord_naturality (c := 𝟙 L) (((congrArg (· ≫ a ≫ (wordValues x V' E' n).map d)
    ((wordValues x V E n).map_id L))).trans (Category.id_comp _)) (𝟙 P)
  exact ((congrArg (· ≫ _) ((labelWords x V E n).map_id (L, P))).trans
    (Category.id_comp _)).symm.trans h

/-- Squares of values give squares of words. -/
theorem wordMap_square {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n} {L : 𝒱 × (Fin m → 𝒲)}
    {L' : 𝒱 × (Fin n → 𝒲)} {M : 𝒱' × (Fin m → 𝒲)} {M' : 𝒱' × (Fin n → 𝒲)}
    {φ : (wordValues x V E m).obj L ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj L')}
    {ψ : (wordValues x V' E' m).obj M ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V' E' n).obj M')}
    {a : (wordValues x V E m).obj L ⟶ (wordValues x V' E' m).obj M}
    {b : (wordValues x V E n).obj L' ⟶ (wordValues x V' E' n).obj M'}
    (h : a ≫ ψ = φ ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) f)).map b)
    (P : sheafColours (pointTuples X n)) :
    wordMap φ P ≫ mapWord b P = mapWord a ((colourPullback f).obj P) ≫ wordMap ψ P :=
  integralMap_square h P

section Words

variable (x) {J : 𝒱 ⥤ 𝒱'} (τ : V ⟶ J ⋙ V') (p : E ⋙ J ⟶ E') {n : ℕ}

/-- **The maps of words** along maps of their labels. -/
def mapWords (U : 𝒱) (W : Fin n → 𝒲) (P : sheafColours (pointTuples X n)) :
    (labelWords x V E n).obj ((U, W), P) ⟶ (labelWords x V' E' n).obj ((J.obj U, W), P) :=
  mapWord (mapValues x τ p U W) P

/-- Maps of words are natural. -/
theorem mapWords_naturality {U U' : 𝒱} (u : U ⟶ U') {W W' : Fin n → 𝒲} (w : W ⟶ W')
    {P P' : sheafColours (pointTuples X n)} (g : P ⟶ P') :
    (labelWords x V E n).map (Prod.mkHom (Prod.mkHom u w) g) ≫ mapWords x τ p U' W' P' =
      mapWords x τ p U W P ≫
        (labelWords x V' E' n).map (Prod.mkHom (Prod.mkHom (J.map u) w) g) :=
  mapWord_naturality (mapValues_naturality x τ p u w) g

/-- Maps of words commute with the exchange of neighbouring labels. -/
theorem mapWords_exchange (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 1))) :
    wordMap (exchangeValues x V E i hs U W) P ≫ mapWords x τ p U _ P =
      mapWords x τ p U W _ ≫ wordMap (exchangeValues x V' E' i hs (J.obj U) W) P :=
  wordMap_square (mapValues_exchange x τ p i hs U W) P

/-- Composites of maps of words. -/
theorem mapWords_comp {𝒱'' : Type*} [Category* 𝒱''] {V'' : 𝒱'' ⥤ sheafColours B} {E'' : 𝒲 ⥤ 𝒱''}
    {J' : 𝒱' ⥤ 𝒱''} (τ' : V' ⟶ J' ⋙ V'') (p' : E' ⋙ J' ⟶ E'') (U : 𝒱) (W : Fin n → 𝒲)
    (P : sheafColours (pointTuples X n)) :
    mapWords x τ p U W P ≫ mapWords x τ' p' (J.obj U) W P = mapWords x (J := J ⋙ J')
      (τ ≫ Functor.whiskerLeft J τ') (Functor.whiskerRight p J' ≫ p') U W P := by
  have h (Q : prod (localSystems X B) (pointTuples X n) ⟶ B) {M N R : sheafColours B}
      {a : M ⟶ N} {b : N ⟶ R} {c : M ⟶ R} (h : a ≫ b = c) :
      (colourPullback Q).map a ≫ (colourPullback Q).map b = (colourPullback Q).map c := by
    rw [← Functor.map_comp, h]
  have h' (U : 𝒱) {Y : 𝒱'} {Z : 𝒱''} (a : J.obj U ⟶ Y) (b : J'.obj Y ⟶ Z) :
      (τ.app U ≫ V'.map a) ≫ τ'.app Y ≫ V''.map b =
        (τ.app U ≫ τ'.app (J.obj U)) ≫ V''.map (J'.map a ≫ b) := by
    rw [Category.assoc, τ'.naturality_assoc, V''.map_comp, Category.assoc]
    rfl
  refine ((integrate X (localSystems X B) (ULift.{u} (Fin n))).map_comp _ _).symm.trans
    (congrArg (integrate X (localSystems X B) (ULift.{u} (Fin n))).map
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) ?_ (Category.comp_id _))))
  refine (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (h _ rfl) ?_)
  exact ((tensorTuples _ n).map_comp _ _).symm.trans (congrArg (tensorTuples _ n).map (funext
    fun j => h _ (h' _ _ _)))

omit τ p in
/-- The map of words of the identity is the identity. -/
theorem mapWords_id (U : 𝒱) (W : Fin n → 𝒲) (P : sheafColours (pointTuples X n)) :
    mapWords x (J := 𝟭 𝒱) (V' := V) (𝟙 V) (𝟙 E) U W P =
      𝟙 ((labelWords x V E n).obj ((U, W), P)) := by
  have h (Q : prod (localSystems X B) (pointTuples X n) ⟶ B) {M : sheafColours B} {a : M ⟶ M}
      (h : a = 𝟙 M) : (colourPullback Q).map a = 𝟙 _ := by
    rw [h, CategoryTheory.Functor.map_id]
  have h' : mapValues x (J := 𝟭 𝒱) (V' := V) (𝟙 V) (𝟙 E) U W =
      𝟙 ((wordValues x V E n).obj (U, W)) :=
    (congrArg₂ (· ⊗ₘ ·) (h _ rfl) ((congrArg (tensorTuples _ n).map (funext fun j => h _
      ((Category.id_comp _).trans (V.map_id _)))).trans ((tensorTuples _ n).map_id _))).trans
        (id_tensorHom_id _ _)
  exact (congrArg (mapWord · P) h').trans ((congrArg (integrate X (localSystems X B)
    (ULift.{u} (Fin n))).map (id_tensorHom_id _ _)).trans
      ((integrate X (localSystems X B) (ULift.{u} (Fin n))).map_id _))

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒱'] [V.Monoidal] [V'.Monoidal] [J.Monoidal]
  [NatTrans.IsMonoidal τ]

/-- Maps of words commute with labels that move. -/
theorem mapWords_move {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin n → 𝒲) (P : sheafColours (pointTuples X (n + 1))) :
    wordMap (moveValues V E h₀ hf U W₀ W) P ≫ mapWords x τ p U _ P =
      mapWords x τ p (U ⊗ E.obj W₀) W _ ≫ (labelWords x V' E' n).map (Prod.mkHom (Prod.mkHom
        (δ J U (E.obj W₀) ≫ J.obj U ◁ p.app W₀) (𝟙 W)) (𝟙 _)) ≫
          wordMap (moveValues V' E' h₀ hf (J.obj U) W₀ W) P :=
  (wordMap_square (mapValues_move x τ p h₀ hf U W₀ W) P).trans
    ((congrArg (· ≫ _) (mapWord_comp _ _ _)).trans (Category.assoc _ _ _))

/-- Maps of words commute with labels that come together. -/
theorem mapWords_join [MonoidalCategory 𝒲] [E.Monoidal] [E'.Monoidal] [NatTrans.IsMonoidal p]
    {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 2))) :
    wordMap (joinValues x V E h₀ hf U W₀ W) P ≫ mapWords x τ p U _ P =
      mapWords x τ p U _ _ ≫ wordMap (joinValues x V' E' h₀ hf (J.obj U) W₀ W) P :=
  wordMap_square (mapValues_join x τ p h₀ hf U W₀ W) P

end Words

end SatakeTheory.MainEquivalence

end
