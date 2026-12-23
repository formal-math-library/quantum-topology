import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedWords

/-!
# Products of values at a point with words

Let `D` be a monoidal functor to the labels of words.  The product of the sheaf of a word in labels
`D a` with the value of a label `K` at the point `x` is the sheaf of the word with a further factor
`K` at `x`.  This holds with all maps of words.

## Main definition and result

* `MainEquivalence.LabelWord.twistIso`: the isomorphism.
* `MainEquivalence.LabelWord.value_comp_twistIso`: it is natural in maps of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.OplaxMonoidal
  SatakeTheory.MainEquivalence

open SatakeTheory.Tori (entryPoint)

namespace MainEquivalence

section General

variable {𝒜 : Type*} [Category* 𝒜]

/-- Composites of squares under a further factor. -/
private theorem whiskerLeft_comp_square [MonoidalCategory 𝒜] {A L M N L' M' N' : 𝒜} {a : L ⟶ M}
    {b : M ⟶ N} {l : A ⊗ L ⟶ L'} {m : A ⊗ M ⟶ M'} {n : A ⊗ N ⟶ N'} {a' : L' ⟶ M'} {b' : M' ⟶ N'}
    (h : A ◁ a ≫ m = l ≫ a') (h' : A ◁ b ≫ n = m ≫ b') : A ◁ (a ≫ b) ≫ n = l ≫ a' ≫ b' := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h', reassoc_of% h]

/-- Composites of three maps of a functor. -/
private theorem map_comp_map_comp {ℬ : Type*} [Category* ℬ] (F : 𝒜 ⥤ ℬ) {L M N K : 𝒜} {S T : ℬ}
    {a : L ⟶ M} {b : M ⟶ N} {c : N ⟶ K} {d : L ⟶ K} (h : a ≫ b ≫ c = d) (l : S ⟶ F.obj L)
    (t : F.obj K ⟶ T) : l ≫ F.map a ≫ F.map b ≫ F.map c ≫ t = l ≫ F.map d ≫ t := by
  rw [← h]
  simp

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒰 𝒱 : Type*} [Category* 𝒰] [MonoidalCategory 𝒰]
  [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒰 ⥤ sheafColours B) [V.Monoidal] (D : 𝒱 ⥤ 𝒰) [D.Monoidal]

/-- Labels that move, for a composite of functors. -/
theorem moveValues_comp {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U W₀ : 𝒱) (W : Fin n → 𝒱) :
    moveValues (D ⋙ V) (𝟭 𝒱) h₀ hf U W₀ W =
      (wordValues x V D n).map (Prod.mkHom (δ D U W₀) (𝟙 W)) ≫
        moveValues V D h₀ hf (D.obj U) W₀ W := by
  have h : δ ((D ⋙ V) ⋙ colourPullback (prod.fst _ (pointTuples X n) ≫ evaluationAt x B)) U
      ((𝟭 𝒱).obj W₀) =
      (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map (δ D U W₀) ≫
        δ (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)) (D.obj U) (D.obj W₀) := by simp
  let T := Functor.pi (fun j => D ⋙ V ⋙ colourPullback (universalValue X B j)) ⋙ tensorTuples _ n
  have h' : (wordValues x V D n).map (Prod.mkHom (δ D U W₀) (𝟙 W)) =
      (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map (δ D U W₀) ▷ T.obj W :=
    (congrArg (fun t : T.obj W ⟶ T.obj W => (V ⋙ colourPullback (prod.fst _ _ ≫
      evaluationAt x B)).map (δ D U W₀) ⊗ₘ t) (T.map_id W)).trans (tensorHom_id _ _)
  rw [h']
  unfold moveValues
  rw [h, comp_whiskerRight, Category.assoc]
  rfl

/-- Labels that come together, for a composite of functors. -/
theorem joinValues_comp {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U W₀ : 𝒱)
    (W : Fin (n + 1) → 𝒱) : joinValues x (D ⋙ V) (𝟭 𝒱) h₀ hf U W₀ W =
      joinValues x V D h₀ hf (D.obj U) W₀ W := by
  have h : δ (𝟭 𝒱 ⋙ (D ⋙ V) ⋙ colourPullback (universalValue X B 0)) W₀ (W 0) =
      δ (D ⋙ V ⋙ colourPullback (universalValue X B (0 : Fin (n + 1)))) W₀ (W 0) := by simp
  unfold joinValues
  rw [h]
  rfl

variable [IsProper X.hom]

namespace LabelWord

variable {V D}

omit [MonoidalCategory 𝒰] [V.Monoidal] [MonoidalCategory 𝒱] [D.Monoidal] in
/-- Maps of crystals, for a composite of functors. -/
private theorem map_crystal {n : ℕ} (L : 𝒱 × (Fin n → 𝒱)) {P P' : sheafColours (pointTuples X n)}
    (p : P ⟶ P') : (labelWords x (D ⋙ V) (𝟭 𝒱) n).map (Prod.mkHom (𝟙 L) p) =
      (labelWords x V D n).map (Prod.mkHom (𝟙 (D.obj L.1, L.2)) p) :=
  congrArg (fun a : D.obj L.1 ⟶ D.obj L.1 => (labelWords x V D n).map
    (Prod.mkHom (Prod.mkHom a (𝟙 L.2)) p)) (D.map_id L.1)

private theorem value_exchange {n : ℕ} (i : Fin n)
    {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒱) {P P' : sheafColours (pointTuples X (n + 1))}
    (p : P ⟶ (colourPullback s).obj P') : Hom.value (V := D ⋙ V) (.exchange i hs U W p) =
      crystalMap (exchangeValues x V D i hs (D.obj U) W) p := by
  unfold Hom.value crystalMap
  exact congrArg (fun t => t ≫ wordMap (exchangeValues x V D i hs (D.obj U) W) P')
    (map_crystal (U, W) p)

private theorem value_move {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U U' W₀ : 𝒱}
    (u : U ⟶ U' ⊗ W₀) (W : Fin n → 𝒱) {P : sheafColours (pointTuples X n)}
    {P' : sheafColours (pointTuples X (n + 1))} (p : P ⟶ (colourPullback f).obj P') :
    Hom.value (V := D ⋙ V) (.move h₀ hf u W p) =
      (labelWords x V D n).map (Prod.mkHom (Prod.mkHom (D.map u) (𝟙 W)) p) ≫
        (labelWords x V D n).map (Prod.mkHom (Prod.mkHom (δ D U' W₀) (𝟙 W)) (𝟙 _)) ≫
          wordMap (moveValues V D h₀ hf (D.obj U') W₀ W) P' := by
  rw [map_labels_comp_wordMap, ← moveValues_comp]
  unfold Hom.value
  exact congrArg (fun t => t ≫ wordMap (moveValues (D ⋙ V) (𝟭 𝒱) h₀ hf U' W₀ W) P') rfl

private theorem value_join {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U W₀ : 𝒱)
    (W : Fin (n + 1) → 𝒱) {P : sheafColours (pointTuples X (n + 1))}
    {P' : sheafColours (pointTuples X (n + 2))} (p : P ⟶ (colourPullback f).obj P') :
    Hom.value (V := D ⋙ V) (.join h₀ hf U W₀ W p) =
      crystalMap (joinValues x V D h₀ hf (D.obj U) W₀ W) p := by
  rw [← joinValues_comp]
  unfold Hom.value crystalMap
  exact congrArg (fun t => t ≫ wordMap (joinValues x (D ⋙ V) (𝟭 𝒱) h₀ hf U W₀ W) P')
    (map_crystal (U, Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) p)

variable (V D) (K : 𝒰)

omit [MonoidalCategory 𝒱] [D.Monoidal] in
/-- Maps of words with a map of crystals commute with products with values at `x`. -/
theorem crystalMap_comp_multiplyWord {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n} {U U' : 𝒰}
    {W : Fin m → 𝒱} {W' : Fin n → 𝒱} {φ : (wordValues x V D m).obj (U, W) ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V D n).obj (U', W'))}
    {φ' : (wordValues x V D m).obj (K ⊗ U, W) ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj
        ((wordValues x V D n).obj (K ⊗ U', W'))} {P' : sheafColours (pointTuples X n)}
    (h : _ ◁ wordMap φ P' ≫ (multiplyWord x V D K U' W' P').hom =
      (multiplyWord x V D K U W _).hom ≫ wordMap φ' P') {P : sheafColours (pointTuples X m)}
    (p : P ⟶ (colourPullback f).obj P') :
    _ ◁ crystalMap φ p ≫ (multiplyWord x V D K U' W' P').hom =
      (multiplyWord x V D K U W P).hom ≫ crystalMap φ' p := by
  refine whiskerLeft_comp_square ((multiplyWord_naturality x V D K (𝟙 U) (𝟙 W) p).trans ?_) h
  rw [MonoidalCategory.whiskerLeft_id]
  rfl

omit [MonoidalCategory 𝒱] [D.Monoidal] in
/-- Labels that move commute with products with values at `x`. -/
theorem move_comp_multiplyWord {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U U₁ U' : 𝒰} {W₀ : 𝒱}
    (u : U ⟶ U₁) (u' : U₁ ⟶ U' ⊗ D.obj W₀) (W : Fin n → 𝒱) {P : sheafColours (pointTuples X n)}
    {P' : sheafColours (pointTuples X (n + 1))} (p : P ⟶ (colourPullback f).obj P') :
    _ ◁ ((labelWords x V D n).map (Prod.mkHom (Prod.mkHom u (𝟙 W)) p) ≫
      (labelWords x V D n).map (Prod.mkHom (Prod.mkHom u' (𝟙 W)) (𝟙 _)) ≫
        wordMap (moveValues V D h₀ hf U' W₀ W) P') ≫ (multiplyWord x V D K U' _ P').hom =
      (multiplyWord x V D K U W P).hom ≫ (labelWords x V D n).map
        (Prod.mkHom (Prod.mkHom (K ◁ (u ≫ u') ≫ (α_ _ _ _).inv) (𝟙 W)) p) ≫
          wordMap (moveValues V D h₀ hf (K ⊗ U') W₀ W) P' := by
  have h : Prod.mkHom (Prod.mkHom (K ◁ u) (𝟙 W)) p ≫ Prod.mkHom (Prod.mkHom (K ◁ u') (𝟙 W)) (𝟙 _) ≫
      Prod.mkHom (Prod.mkHom (α_ _ _ _).inv (𝟙 W)) (𝟙 _) =
        Prod.mkHom (Prod.mkHom (K ◁ (u ≫ u') ≫ (α_ _ _ _).inv) (𝟙 W)) p :=
    Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  exact (whiskerLeft_comp_square (multiplyWord_naturality x V D K u (𝟙 W) p)
    (whiskerLeft_comp_square (multiplyWord_naturality x V D K u' (𝟙 W) (𝟙 _))
      (multiplyWord_move x V D K U' W₀ h₀ hf W P'))).trans
        (map_comp_map_comp (labelWords x V D n) h _ _)

/-- **Products of values at `x` with words** are words with a further factor. -/
def twistIso (a : LabelWord x 𝒱) :
    (colourPullback (evaluationAt x B)).obj (V.obj K) ⊗ a.sheaf (D ⋙ V) ≅ a.twist V D K :=
  multiplyWord x V D K (D.obj a.labels.1) a.labels.2 a.crystal

variable {K} in
private theorem value_comp_twistIso_move {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U U' W₀ : 𝒱}
    (u : U ⟶ U' ⊗ W₀) (W : Fin n → 𝒱) {P : sheafColours (pointTuples X n)}
    {P' : sheafColours (pointTuples X (n + 1))} (p : P ⟶ (colourPullback f).obj P') :
    _ ◁ Hom.value (V := D ⋙ V) (.move h₀ hf u W p) ≫
      (twistIso V D K ⟨n + 1, (U', Fin.cons W₀ W), P'⟩).hom =
        (twistIso V D K ⟨n, (U, W), P⟩).hom ≫ Hom.twist K (.move h₀ hf u W p) := by
  have h := move_comp_multiplyWord V D K h₀ hf (D.map u) (δ D U' W₀) W p
  have h' : Hom.twist K (.move h₀ hf u W p) = (labelWords x V D _).map
      (Prod.mkHom (Prod.mkHom (K ◁ (D.map u ≫ δ D U' W₀) ≫ (α_ _ _ _).inv) (𝟙 W)) p) ≫
        wordMap (moveValues V D h₀ hf (K ⊗ D.obj U') W₀ W) P' := rfl
  rw [value_move, h']
  exact h

/-- **Products of values at `x` with words** have the maps of words with a further factor. -/
theorem value_comp_twistIso {a b : LabelWord x 𝒱} (i : a.Hom b) :
    _ ◁ Hom.value (V := D ⋙ V) i ≫ (b.twistIso V D K).hom =
      (a.twistIso V D K).hom ≫ i.twist K := by
  cases i with
  | map f => exact multiplyWord_naturality x V D K (D.map f.1.1) f.1.2 f.2
  | exchange i hs U W p =>
    rw [value_exchange]
    exact crystalMap_comp_multiplyWord V D K
      (multiplyWord_exchange x V D K (D.obj U) i hs W _) p
  | move h₀ hf u W p => exact value_comp_twistIso_move V D h₀ hf u W p
  | @join n f h₀ hf U W₀ W P P' p =>
    rw [value_join]
    exact crystalMap_comp_multiplyWord V D K
      (multiplyWord_join x V D K (D.obj U) W₀ h₀ hf W P') p

end LabelWord

end MainEquivalence

end
