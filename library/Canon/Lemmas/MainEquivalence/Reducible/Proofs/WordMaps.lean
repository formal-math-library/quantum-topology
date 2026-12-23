import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Maps of labels and maps of words

The maps of words that come from a map between the tuples of points are natural: neighbouring labels
that change places, labels that move and labels that come together commute with maps of labels and
maps of crystals.

## Main results

* `SatakeTheory.MainEquivalence.wordMap_naturality`: maps of words.
* `SatakeTheory.MainEquivalence.exchangeValues_naturality`: neighbouring labels change places.
* `SatakeTheory.MainEquivalence.moveValues_naturality`: a label moves.
* `SatakeTheory.MainEquivalence.joinValues_naturality`: two labels come together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section General

variable {C D : Type*} [Category* C] [Category* D]

/-- Equal functors have equal values on arrows. -/
theorem map_comp_eqToHom {F G : C ⥤ D} (h : F = G) {M N : C} (a : M ⟶ N)
    (hM : F.obj M = G.obj M) (hN : F.obj N = G.obj N) :
    F.map a ≫ eqToHom hN = eqToHom hM ≫ G.map a := by
  subst h
  simp

/-- Composites of squares. -/
private theorem comp_square {K L M N K' L' M' N' : C} {s : K ⟶ K'} {p : K ⟶ L} {q : L ⟶ M}
    {m : M ⟶ M'} {z : M ⟶ N} {p' : K' ⟶ L'} {q' : L' ⟶ M'} {z' : M' ⟶ N'} {w : N ⟶ N'}
    (h₁ : s ≫ p' ≫ q' = (p ≫ q) ≫ m) (h₂ : m ≫ z' = z ≫ w) :
    s ≫ p' ≫ q' ≫ z' = (p ≫ q ≫ z) ≫ w := by
  rw [← Category.assoc p', ← Category.assoc s, h₁, Category.assoc, h₂]
  simp only [Category.assoc]

variable [MonoidalCategory C] [MonoidalCategory D]

/-- Tensor products of squares over a monoidal functor. -/
theorem tensorHom_comp_μ (F : C ⥤ D) [F.LaxMonoidal] {A A' M M' : D} {Y Y' Z Z' : C} {a : A ⟶ A'}
    {b : M ⟶ M'} {u : A ⟶ F.obj Y} {u' : A' ⟶ F.obj Y'} {v : M ⟶ F.obj Z} {v' : M' ⟶ F.obj Z'}
    {y : Y ⟶ Y'} {z : Z ⟶ Z'} (h₁ : a ≫ u' = u ≫ F.map y) (h₂ : b ≫ v' = v ≫ F.map z) :
    (a ⊗ₘ b) ≫ (u' ⊗ₘ v') ≫ μ F Y' Z' = ((u ⊗ₘ v) ≫ μ F Y Z) ≫ F.map (y ⊗ₘ z) := by
  rw [tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom_assoc, μ_natural,
    Category.assoc]

/-- Associators and a map to a tensor product. -/
theorem tensorHom_comp_associator {A A' A₁ A₁' A₂ A₂' T T' : C} {a : A ⟶ A'} {a₁ : A₁ ⟶ A₁'}
    {a₂ : A₂ ⟶ A₂'} {d : A ⟶ A₁ ⊗ A₂} {d' : A' ⟶ A₁' ⊗ A₂'} (h : a ≫ d' = d ≫ (a₁ ⊗ₘ a₂))
    (t : T ⟶ T') : (a ⊗ₘ t) ≫ d' ▷ T' ≫ (α_ _ _ _).hom =
      (d ▷ T ≫ (α_ _ _ _).hom) ≫ (a₁ ⊗ₘ a₂ ⊗ₘ t) := by
  rw [Category.assoc, ← associator_naturality, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h, Category.comp_id,
    Category.id_comp]

/-- The exchange of neighbouring factors is natural. -/
theorem exchangeFactors_naturality [BraidedCategory C] {n : ℕ} (i : Fin n) {a b : Fin (n + 1) → C}
    (f : ∀ j, a j ⟶ b j) : tensorTupleMap f ≫ exchangeFactors i b =
      exchangeFactors i a ≫ tensorTupleMap fun j => f (exchangeIndex i j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine i.cases ?_ fun i => ?_
    · have h {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
          (f ⊗ₘ g ⊗ₘ h) ≫ (α_ X' Y' Z').inv ≫ (β_ X' Y').hom ▷ Z' ≫ (α_ Y' X' Z').hom =
            ((α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom) ≫ (g ⊗ₘ f ⊗ₘ h) := by
        rw [associator_inv_naturality_assoc, Category.assoc, Category.assoc,
          ← associator_naturality, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality, Category.comp_id,
          Category.id_comp]
      exact h _ _ _
    · change (f 0 ⊗ₘ tensorTupleMap fun j : Fin (n + 1) => f j.succ) ≫
        b 0 ◁ exchangeFactors i (fun j => b j.succ) =
          a 0 ◁ exchangeFactors i (fun j => a j.succ) ≫
            (f 0 ⊗ₘ tensorTupleMap fun j => f (exchangeIndex i j).succ)
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih,
        Category.comp_id, Category.id_comp]

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- Pullback of arrows along a composite. -/
theorem colourPullback_map_comp_eqToHom {Y Y' Z Z' : Prestack k} {f : Y ⟶ Y'} {g : Y' ⟶ Z}
    {f' : Y ⟶ Z'} {g' : Z' ⟶ Z} (w : f ≫ g = f' ≫ g') {M N : sheafColours Z} (a : M ⟶ N) :
    (colourPullback f).map ((colourPullback g).map a) ≫ eqToHom (colourPullback_obj_eq w N) =
      eqToHom (colourPullback_obj_eq w M) ≫ (colourPullback f').map ((colourPullback g').map a) :=
  map_comp_eqToHom (((colourPullback_comp (rfl : f ≫ g = _)).symm.trans
    (congrArg colourPullback w)).trans (colourPullback_comp (rfl : f' ≫ g' = _))) a _ _

/-- Pullback of arrows along a composite. -/
theorem colourPullback_map_eqToHom {Y Y' Z : Prestack k} {f : Y ⟶ Y'} {g : Y' ⟶ Z} {h : Y ⟶ Z}
    (w : f ≫ g = h) {M N : sheafColours Z} (a : M ⟶ N) :
    (colourPullback h).map a ≫ eqToHom (colourPullback_obj_of_comp w N) =
      eqToHom (colourPullback_obj_of_comp w M) ≫
        (colourPullback f).map ((colourPullback g).map a) :=
  map_comp_eqToHom (colourPullback_comp w) a _ _

/-- Integrals with a map between the tuples of points are natural. -/
theorem integralMap_naturality [IsProper X.hom] {T : Prestack k} {ι κ : Type u} [Fintype ι]
    [Fintype κ] {f : tuplesDeRham X κ ⟶ tuplesDeRham X ι}
    {A₁ A₂ : sheafColours (prod T (tuplesDeRham X κ))}
    {A₁' A₂' : sheafColours (prod T (tuplesDeRham X ι))} {a : A₁ ⟶ A₂} {b : A₁' ⟶ A₂'}
    {φ₁ : A₁ ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A₁'}
    {φ₂ : A₂ ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A₂'}
    (h : a ≫ φ₂ = φ₁ ≫ (colourPullback (prod.map (𝟙 T) f)).map b) :
    (integrate X T κ).map a ≫ integralMap f φ₂ = integralMap f φ₁ ≫ (integrate X T ι).map b := by
  have hw : prod.map (𝟙 T) f ≫ prod.fst T (tuplesDeRham X ι) = prod.fst _ _ :=
    (prod.map_fst _ _).trans (Category.comp_id _)
  have h₁ := (integrateAdjunction X T ι).unit.naturality b
  unfold integralMap
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  refine congrArg ((integrateAdjunction X T κ).homEquiv _ _).symm ?_
  rw [reassoc_of% h, ← Functor.map_comp_assoc, Category.assoc, Category.assoc]
  refine congrArg (φ₁ ≫ ·) ((congrArg (fun g => (colourPullback _).map g ≫ eqToHom _) h₁).trans ?_)
  rw [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (map_comp_eqToHom ((colourPullback_comp rfl).symm.trans
    (congrArg colourPullback hw)) ((integrate X T ι).map b) _ _)

variable {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] [Category* 𝒲] {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱} {m n : ℕ}

omit [MonoidalCategory 𝒱] in
/-- **Words with a map between the tuples of points** are natural. -/
theorem wordMap_naturality [IsProper X.hom] {f : pointTuples X m ⟶ pointTuples X n}
    {L₁ L₂ : 𝒱 × (Fin m → 𝒲)} {L₁' L₂' : 𝒱 × (Fin n → 𝒲)} {a : L₁ ⟶ L₂} {b : L₁' ⟶ L₂'}
    {φ₁ : (wordValues x V E m).obj L₁ ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj L₁')}
    {φ₂ : (wordValues x V E m).obj L₂ ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj L₂')}
    (h : (wordValues x V E m).map a ≫ φ₂ = φ₁ ≫ (colourPullback (prod.map (𝟙 _) f)).map
      ((wordValues x V E n).map b)) {P P' : sheafColours (pointTuples X n)} (g : P ⟶ P') :
    (labelWords x V E m).map (a, (colourPullback f).map g) ≫ wordMap φ₂ P' =
      wordMap φ₁ P ≫ (labelWords x V E n).map (b, g) :=
  integralMap_naturality (tensorHom_comp_μ (colourPullback _) h
    (colourPullback_map_comp_eqToHom (prod.map_snd (𝟙 (localSystems X B)) f).symm g))

omit [MonoidalCategory 𝒱] in
/-- The value at `x` is natural in the label. -/
theorem fixedValue_naturality {f : pointTuples X m ⟶ pointTuples X n} {U U' : 𝒱} (u : U ⟶ U') :
    (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map u ≫ fixedValue x V f U' =
      fixedValue x V f U ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) f)).map
        ((V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map u) :=
  colourPullback_map_eqToHom (by rw [← Category.assoc, prod.map_fst, Category.comp_id]) (V.map u)

omit [MonoidalCategory 𝒱] in
/-- **Neighbouring labels that change places** are natural. -/
theorem exchangeValues_naturality (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) {U U' : 𝒱} (u : U ⟶ U')
    {W W' : Fin (n + 1) → 𝒲} (w : ∀ j, W j ⟶ W' j) :
    (wordValues x V E (n + 1)).map ((u, w) : (U, W) ⟶ (U', W')) ≫ exchangeValues x V E i hs U' W' =
      exchangeValues x V E i hs U W ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) s)).map
        ((wordValues x V E (n + 1)).map ((u, fun j => w (exchangeIndex i j)) :
          (U, W ∘ exchangeIndex i) ⟶ (U', W' ∘ exchangeIndex i))) := by
  refine tensorHom_comp_μ (colourPullback _) (fixedValue_naturality u) ?_
  have h := exchangeFactors_naturality i fun j =>
    (E ⋙ V ⋙ colourPullback (universalValue X B j)).map (w j)
  have h' := tensorTupleMap_comp_tupleMap (colourPullback (prod.map (𝟙 (localSystems X B)) s))
    fun j => colourPullback_map_eqToHom (prodMap_universalValue (hs j))
      (V.map (E.map (w (exchangeIndex i j))))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))

/-- A map of tuples from a map of the first entries and one of the others. -/
def consHom {W₀ W₀' : 𝒲} (w₀ : W₀ ⟶ W₀') {W W' : Fin n → 𝒲} (w : W ⟶ W') :
    (Fin.cons W₀ W : Fin (n + 1) → 𝒲) ⟶ Fin.cons W₀' W' :=
  Fin.cases w₀ w

theorem consHom_id (W₀ : 𝒲) (W : Fin n → 𝒲) : consHom (𝟙 W₀) (𝟙 W) = 𝟙 _ :=
  funext (Fin.cases rfl fun _ => rfl)

theorem consHom_comp {W₀ W₀' W₀'' : 𝒲} (a₀ : W₀ ⟶ W₀') (b₀ : W₀' ⟶ W₀'') {W W' W'' : Fin n → 𝒲}
    (a : W ⟶ W') (b : W' ⟶ W'') :
    consHom a₀ a ≫ consHom b₀ b = consHom (a₀ ≫ b₀) (a ≫ b) :=
  funext (Fin.cases rfl fun _ => rfl)

/-- **A label that moves** is natural. -/
theorem moveValues_naturality [V.Monoidal] {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U U' : 𝒱} (u : U ⟶ U')
    {W₀ W₀' : 𝒲} (w₀ : W₀ ⟶ W₀') {W W' : Fin n → 𝒲} (w : W ⟶ W') :
    (wordValues x V E n).map (Prod.mkHom (u ⊗ₘ E.map w₀) w) ≫ moveValues V E h₀ hf U' W₀' W' =
      moveValues V E h₀ hf U W₀ W ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) f)).map
        ((wordValues x V E (n + 1)).map (Prod.mkHom u (consHom w₀ w))) := by
  let F := colourPullback (prod.map (𝟙 (localSystems X B)) f)
  have h₁ := tensorHom_comp_associator (δ_natural (V ⋙ colourPullback (prod.fst (localSystems X B)
    (pointTuples X n) ≫ evaluationAt x B)) u (E.map w₀)).symm
      (tensorTupleMap fun j => (E ⋙ V ⋙ colourPullback (universalValue X B j)).map (w j))
  have h₂ := tensorTupleMap_comp_tupleMap F fun j => colourPullback_map_eqToHom
    (prodMap_universalValue (hf j)) (V.map (E.map (w j)))
  have h₃ := tensorHom_comp_μ F (colourPullback_map_eqToHom (prodMap_universalValue_of_point h₀)
    (V.map (E.map w₀))) h₂
  exact comp_square h₁ (tensorHom_comp_μ F (fixedValue_naturality u) h₃)

/-- **Two labels that come together** are natural. -/
theorem joinValues_naturality [V.Monoidal] [MonoidalCategory 𝒲] [E.Monoidal]
    {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U U' : 𝒱} (u : U ⟶ U')
    {W₀ W₀' : 𝒲} (w₀ : W₀ ⟶ W₀') {W W' : Fin (n + 1) → 𝒲} (w : ∀ j, W j ⟶ W' j) :
    (wordValues x V E (n + 1)).map (Prod.mkHom u (consHom (w₀ ⊗ₘ w 0) fun j => w j.succ)) ≫
        joinValues x V E h₀ hf U' W₀' W' =
      joinValues x V E h₀ hf U W₀ W ≫ (colourPullback (prod.map (𝟙 (localSystems X B)) f)).map
        ((wordValues x V E (n + 2)).map (Prod.mkHom u (consHom w₀ w))) := by
  let F := colourPullback (prod.map (𝟙 (localSystems X B)) f)
  have h₁ := tensorHom_comp_associator (δ_natural (E ⋙ V ⋙ colourPullback
    (universalValue X B (0 : Fin (n + 1)))) w₀ (w 0)).symm
      (tensorTupleMap fun j : Fin n => (E ⋙ V ⋙ colourPullback (universalValue X B j.succ)).map
        (w j.succ))
  have h₂ := tensorTupleMap_comp_tupleMap F fun j => colourPullback_map_eqToHom
    (prodMap_universalValue (hf j)) (V.map (E.map (w j)))
  have h₃ := tensorHom_comp_μ F (colourPullback_map_eqToHom (prodMap_universalValue h₀)
    (V.map (E.map w₀))) h₂
  exact tensorHom_comp_μ F (fixedValue_naturality u) (comp_square h₁ h₃)

end SatakeTheory.MainEquivalence

end
