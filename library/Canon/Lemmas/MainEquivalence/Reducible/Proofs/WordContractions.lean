import Canon.Lemmas.MainEquivalence.Reducible.LineContractions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedTwice
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsWithFactor

/-!
# Contractions of words

Let the inverse images of the sheaves of words on the local systems of a group project to sheaves of
words on those of a subgroup, and let labels `L n` have maps `L 1 ⊗ L n ⟶ L (n + 1)`.  Then the
contractions of the inverse images of words with the powers of a form are these projections, up to
isomorphisms that do not change from `n` to `n + 1`.

## Main definitions and result

* `MainEquivalence.projectValue`: the value of a projection at `x`.
* `MainEquivalence.LabelWord.projectWith`: projections of words with a fixed factor.
* `MainEquivalence.exists_wordContraction_eq`: contractions of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

/-- Projections of products with a further factor. -/
private theorem map_comp_tensorHom {C W : Type*} [Category* C] [MonoidalCategory C] [Category* W]
    [MonoidalCategory W] (q : C ⥤ W) [q.Monoidal] {L A A' F : C} {l G G' F' : W} {m : L ⊗ A ⟶ A'}
    {θ : q.obj L ⟶ l} {φ : q.obj A ⟶ G} {φ' : q.obj A' ⟶ G'} {m' : l ⊗ G ⟶ G'}
    (h : q.map m ≫ φ' = δ q _ _ ≫ (θ ⊗ₘ φ) ≫ m') (ψ : q.obj F ⟶ F') :
    q.map ((α_ _ _ _).inv ≫ m ▷ F) ≫ δ q _ _ ≫ (φ' ⊗ₘ ψ) =
      δ q _ _ ≫ (θ ⊗ₘ δ q _ _ ≫ (φ ⊗ₘ ψ)) ≫ (α_ _ _ _).inv ≫ m' ▷ F' := by
  have h₁ := Functor.OplaxMonoidal.associativity_inv q L A F
  rw [q.map_comp, Category.assoc, ← δ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    h, Category.id_comp]
  have h₂ : (δ q L A ≫ (θ ⊗ₘ φ) ≫ m' ⊗ₘ ψ) = δ q L A ▷ q.obj F ≫ ((θ ⊗ₘ φ) ⊗ₘ ψ) ≫ m' ▷ F' := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have h₃ : (θ ⊗ₘ δ q A F ≫ (φ ⊗ₘ ψ)) = q.obj L ◁ δ q A F ≫ (θ ⊗ₘ φ ⊗ₘ ψ) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h₂, ← reassoc_of% h₁, h₃, Category.assoc, associator_inv_naturality_assoc]

/-- Projections of products are natural. -/
private theorem map_whiskerRight_comp_tensorHom {C W : Type*} [Category* C] [MonoidalCategory C]
    [Category* W] [MonoidalCategory W] (q : C ⥤ W) [q.Monoidal] {A A' F : C} {G G' F' : W}
    {m : A ⟶ A'} {φ : q.obj A ⟶ G} {φ' : q.obj A' ⟶ G'} {g : G ⟶ G'} (h : q.map m ≫ φ' = φ ≫ g)
    (ψ : q.obj F ⟶ F') :
    q.map (m ▷ F) ≫ δ q _ _ ≫ (φ' ⊗ₘ ψ) = (δ q _ _ ≫ (φ ⊗ₘ ψ)) ≫ g ▷ F' := by
  rw [← δ_natural_left_assoc, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, h,
    Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- Images of split epimorphisms, after a product. -/
private theorem epi_whiskerLeft_map {C W : Type*} [Category* C] [Category* W] [MonoidalCategory W]
    (q : C ⥤ W) {A B : C} {s : A ⟶ B} {t : B ⟶ A} (h : t ≫ s = 𝟙 B) (K : W) :
    Epi (K ◁ q.map s) :=
  have : IsSplitEpi (K ◁ q.map s) := ⟨⟨⟨K ◁ q.map t, by
    rw [← MonoidalCategory.whiskerLeft_comp, ← q.map_comp, h, q.map_id,
      MonoidalCategory.whiskerLeft_id]⟩⟩⟩
  inferInstance

/-- Products with two values in a row, with a further factor. -/
private theorem whiskerLeft_mul_step {C : Type*} [Category* C] [MonoidalCategory C]
    {l l' l'' A A₁ A₂ A₃ : C} {m' : l' ⊗ A ⟶ A₁} {m : l ⊗ A₁ ⟶ A₂} {i : A₂ ⟶ A₃}
    {p : l ⊗ l' ⟶ l''} {m'' : l'' ⊗ A ⟶ A₃}
    (h : l ◁ m' ≫ m ≫ i = (α_ _ _ _).inv ≫ p ▷ _ ≫ m'') (F : C) :
    l ◁ ((α_ _ _ _).inv ≫ m' ▷ F) ≫ ((α_ _ _ _).inv ≫ m ▷ F) ≫ i ▷ F =
      (α_ _ _ _).inv ≫ p ▷ _ ≫ (α_ _ _ _).inv ≫ m'' ▷ F := by
  have h₁ := congr($h ▷ F)
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp] at h₁ ⊢
  rw [associator_inv_naturality_middle_assoc, h₁]
  simp

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {BG BM : Prestack k} (b : BM ⟶ BG)

/-- The inverse image of the value of a sheaf at `x`. -/
abbrev pulledValue (A : sheafColours BG) : sheafColours (localSystems X BM) :=
  (colourPullback (localSystemsMap X b)).obj ((colourPullback (evaluationAt x BG)).obj A)

variable {x b} {𝒱 : Type*} [Category* 𝒱] {V : 𝒱 ⥤ sheafColours BG} {V' : 𝒱 ⥤ sheafColours BM}
  (τ : V ⋙ colourPullback b ⟶ V')

variable (x) in
/-- **The value at `x` of a projection.** -/
def projectValue (L : 𝒱) :
    pulledValue x b (V.obj L) ⟶ (colourPullback (evaluationAt x BM)).obj (V'.obj L) :=
  eqToHom (colourPullback_obj_comm (localSystemsMap_comp_evaluationAt x b) _) ≫
    (colourPullback (evaluationAt x BM)).map (τ.app L)

variable [MonoidalCategory 𝒱] [V.Monoidal] [V'.Monoidal] [IsProper X.hom]
  (Φ : ∀ a : LabelWord x 𝒱, (colourPullback (localSystemsMap X b)).obj (a.sheaf V) ⟶ a.sheaf V')
  (N : 𝒱)

namespace LabelWord

/-- **The projection of a word with a fixed factor.** -/
def projectWith (a : LabelWord x 𝒱) : (colourPullback (localSystemsMap X b)).obj
    ((sheavesWith V N).obj a) ⟶ (sheavesWith V' N).obj a :=
  δ _ _ _ ≫ (Φ a ⊗ₘ projectValue x τ N)

variable {Φ}

/-- Projections of words with a fixed factor are natural. -/
theorem map_comp_projectWith {a a' : LabelWord x 𝒱} (i : a ⟶ a')
    (h : (colourPullback (localSystemsMap X b)).map (Hom.value (V := V) i) ≫ Φ a' =
      Φ a ≫ Hom.value (V := V') i) :
    (colourPullback (localSystemsMap X b)).map ((sheavesWith V N).map i) ≫ a'.projectWith τ Φ N =
      a.projectWith τ Φ N ≫ (sheavesWith V' N).map i :=
  map_whiskerRight_comp_tensorHom _ h _

/-- Projections of words with a fixed factor absorb values at `x`. -/
theorem mulWith_comp_projectWith {L : 𝒱} {a : LabelWord x 𝒱}
    (h : (colourPullback (localSystemsMap X b)).map (multiplyWord x V (𝟭 _) L _ _ _).hom ≫
        Φ ((mul L).obj a) = δ (colourPullback (localSystemsMap X b)) _ _ ≫
          (projectValue x τ L ⊗ₘ Φ a) ≫ (multiplyWord x V' (𝟭 _) L _ _ _).hom) :
    (colourPullback (localSystemsMap X b)).map (mulWith V N L a).hom ≫
        ((mul L).obj a).projectWith τ Φ N = δ (colourPullback (localSystemsMap X b)) _ _ ≫
          (projectValue x τ L ⊗ₘ a.projectWith τ Φ N) ≫ (mulWith V' N L a).hom :=
  map_comp_tensorHom _ h _

omit [V'.Monoidal] in
/-- Words with a fixed factor absorb two values at `x`. -/
theorem mulWith_step {N L L' L'' : 𝒱} (π : L ⊗ L' ⟶ L'') (a : LabelWord x 𝒱) :
    (colourPullback (evaluationAt x BG)).obj (V.obj L) ◁ (mulWith V N L' a).hom ≫
        (mulWith V N L ((mul L').obj a)).hom ≫ (sheavesWith V N).map (mulHom π a) =
      (α_ _ _ _).inv ≫ (μ (colourPullback (evaluationAt x BG)) _ _ ≫
        (colourPullback (evaluationAt x BG)).map (μ V L L' ≫ V.map π)) ▷ _ ≫
          (mulWith V N L'' a).hom := by
  let s := (labelWords x V (𝟭 𝒱) a.length).map (Prod.mkHom (Prod.mkHom
    ((α_ L L' a.labels.1).inv ≫ π ▷ a.labels.1) (𝟙 a.labels.2)) (𝟙 a.crystal))
  refine whiskerLeft_mul_step (i := s) ?_ _
  have h₁ := multiplyWord_comp_multiplyWord x V (𝟭 𝒱) a.labels.1 a.labels.2 a.crystal L L'
  have h₂ := multiplyWord_comp_map x V (𝟭 𝒱) a.labels.1 a.labels.2 a.crystal π
  have h₃ : (labelWords x V (𝟭 𝒱) a.length).map (Prod.mkHom (Prod.mkHom (α_ L L' a.labels.1).hom
      (𝟙 a.labels.2)) (𝟙 a.crystal)) ≫ s =
        (labelWords x V (𝟭 𝒱) a.length).map (Prod.mkHom (Prod.mkHom (π ▷ a.labels.1)
          (𝟙 a.labels.2)) (𝟙 a.crystal)) := by
    refine ((labelWords x V (𝟭 𝒱) a.length).map_comp _ _).symm.trans (congrArg
      (labelWords x V (𝟭 𝒱) a.length).map (Prod.ext (Prod.ext ?_ (Category.comp_id _))
        (Category.comp_id _)))
    exact Iso.hom_inv_id_assoc (α_ L L' a.labels.1) (π ▷ a.labels.1)
  have h₄ := congr($h₁ ≫ s)
  simp only [Category.assoc] at h₄
  rw [h₃, ← h₂, comp_μ, ← comp_whiskerRight_assoc, Category.assoc, ← Functor.map_comp] at h₄
  exact h₄

omit [V'.Monoidal] in
variable (V) in
/-- Maps of words that come from split epimorphisms of labels have sections. -/
theorem exists_comp_map_mulHom {L L' L'' : 𝒱} (π : L ⊗ L' ⟶ L'') [IsSplitEpi π]
    (a : LabelWord x 𝒱) : ∃ t, t ≫ (sheavesWith V N).map (mulHom π a) = 𝟙 _ := by
  let t : ((L'' ⊗ a.labels.1, a.labels.2), a.crystal) ⟶
      ((L ⊗ L' ⊗ a.labels.1, a.labels.2), a.crystal) :=
    Prod.mkHom (Prod.mkHom (section_ π ▷ _ ≫ (α_ _ _ _).hom) (𝟙 _)) (𝟙 _)
  refine ⟨(labelWords x V (𝟭 𝒱) _).map t ▷ _, (comp_whiskerRight _ _ _).symm.trans
    ((congrArg (· ▷ _) (((labelWords x V (𝟭 𝒱) _).map_comp _ _).symm.trans
      ((congrArg (labelWords x V (𝟭 𝒱) _).map (Prod.ext (Prod.ext ?_ (Category.comp_id _))
        (Category.comp_id _))).trans ((labelWords x V (𝟭 𝒱) _).map_id _)))).trans
          (id_whiskerRight _ _))⟩
  change (section_ π ▷ a.labels.1 ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ π ▷ a.labels.1 = 𝟙 _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, IsSplitEpi.id, id_whiskerRight]

end LabelWord

variable {BL : Prestack k} {m : BM ⟶ BL} {χ : ℕ → sheafColours BL} (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1))
  (i : 𝟙_ _ ≅ χ 0) {K : ℕ → sheafColours (localSystems X BL)}
  (c : ∀ n, (colourPullback (evaluationAt x BL)).obj (χ 1) ⊗ K n ≅ K (n + 1)) {L : ℕ → 𝒱}
  {π : ∀ n, L 1 ⊗ L n ⟶ L (n + 1)}
  {e : ∀ n, pulledValue x m (χ n) ⊗ pulledValue x b (V.obj (L n)) ⟶ 𝟙_ _}
  (he : ∀ n, exteriorMul (colourPullback (localSystemsMap X m))
    (colourPullback (localSystemsMap X b)) (μ (colourPullback (evaluationAt x BL)) _ _ ≫
      (colourPullback (evaluationAt x BL)).map (p n).hom) (μ (colourPullback (evaluationAt x BG))
        _ _ ≫ (colourPullback (evaluationAt x BG)).map (μ V _ _ ≫ V.map (π n))) ≫ e (n + 1) =
      (e 1 ⊗ₘ e n) ≫ (λ_ _).hom)
  {e₁ : pulledValue x m (χ 1) ⊗ (colourPullback (evaluationAt x BM)).obj (V'.obj (L 1)) ≅ 𝟙_ _}
  (h₁ : e 1 = _ ◁ projectValue x τ (L 1) ≫ e₁.hom)
  (hΦ : ∀ {a a' : LabelWord x 𝒱} (i : a ⟶ a'), (colourPullback (localSystemsMap X b)).map
    (LabelWord.Hom.value (V := V) i) ≫ Φ a' = Φ a ≫ LabelWord.Hom.value (V := V') i)
  (hΦ' : ∀ (L : 𝒱) (a : LabelWord x 𝒱),
    (colourPullback (localSystemsMap X b)).map (multiplyWord x V (𝟭 _) L _ _ _).hom ≫
      Φ ((LabelWord.mul L).obj a) = δ (colourPullback (localSystemsMap X b)) _ _ ≫
        (projectValue x τ L ⊗ₘ Φ a) ≫ (multiplyWord x V' (𝟭 _) L _ _ _).hom)

open LabelWord

include he h₁ hΦ hΦ' in
/-- **Contractions of words** with the powers of a form. -/
theorem exists_wordContraction_eq [∀ n, IsSplitEpi (π n)] [IsIso (e 0)] (a : LabelWord x 𝒱)
    {M : sheafColours (localSystems X BM)} {u : ∀ n, (colourPullback (localSystemsMap X m)).obj
      (K n) ⊗ (sheavesWith V' N).obj ((mul (L n)).obj a) ⟶ M} (hu : ∀ n, (colourPullback
        (localSystemsMap X m)).obj (K (n + 1)) ◁ ((mulWith V' N (L 1) _).hom ≫
          (sheavesWith V' N).map (mulHom (π n) a)) ≫ u (n + 1) = (α_ _ _ _).inv ≫
            (lineContraction (colourPullback (localSystemsMap X m)) (c n) e₁).hom ▷ _ ≫ u n) :
    ∃ (f : (colourPullback (localSystemsMap X m)).obj (K 0) ⊗ (colourPullback
        (localSystemsMap X b)).obj ((sheavesWith V N).obj a) ⟶ M)
      (j : (colourPullback (localSystemsMap X m)).obj (K 0) ⊗ (colourPullback
        (localSystemsMap X b)).obj ((sheavesWith V N).obj a) ≅ (colourPullback
          (localSystemsMap X m)).obj (K 0) ⊗ (colourPullback (localSystemsMap X b)).obj
            ((sheavesWith V N).obj ((mul (L 0)).obj a))),
      f = j.hom ≫ _ ◁ projectWith τ Φ N ((mul (L 0)).obj a) ≫ u 0 ∧
      ∀ n, _ ◁ (colourPullback (localSystemsMap X b)).map (mulWith V N (L n) a).inv ≫
        contraction (colourPullback (localSystemsMap X m)) (colourPullback (localSystemsMap X b))
          (chainIso (colourPullback (evaluationAt x BL)) p i c n).hom (e n) _ ≫ f =
            _ ◁ projectWith τ Φ N ((mul (L n)).obj a) ≫ u n := by
  have (n : ℕ) : Epi ((colourPullback (localSystemsMap X m)).obj (K (n + 1)) ◁
      (colourPullback (localSystemsMap X b)).map ((mulWith V N (L 1) ((mul (L n)).obj a)).hom ≫
        (sheavesWith V N).map (mulHom (π n) a))) := by
    obtain ⟨t, ht⟩ := exists_comp_map_mulHom V N (π n) a
    exact epi_whiskerLeft_map _ (t := t ≫ (mulWith V N (L 1) ((mul (L n)).obj a)).inv)
      (by simpa using ht) _
  refine exists_chainContraction_eq (r := colourPullback (localSystemsMap X m))
    (q := colourPullback (localSystemsMap X b)) (v := colourPullback (evaluationAt x BG))
    (v' := colourPullback (evaluationAt x BL)) p i c (𝒱 := fun n => V.obj (L n))
    (π := fun n => μ V _ _ ≫ V.map (π n)) (e := e) he (β := fun n => mulWith V N (L n) a)
    (s := fun n => (mulWith V N (L 1) ((mul (L n)).obj a)).hom ≫
      (sheavesWith V N).map (mulHom (π n) a)) (fun n => mulWith_step (π n) a)
    (l := (colourPullback (evaluationAt x BM)).obj (V'.obj (L 1))) (θ := projectValue x τ (L 1)) h₁
    (G' := fun n => (sheavesWith V' N).obj ((mul (L n)).obj a))
    (Φ := fun n => projectWith τ Φ N ((mul (L n)).obj a)) (s' := fun n =>
      (mulWith V' N (L 1) ((mul (L n)).obj a)).hom ≫ (sheavesWith V' N).map (mulHom (π n) a))
    (fun n => ?_) hu
  rw [Functor.map_comp, Category.assoc, map_comp_projectWith τ N (mulHom (π n) a) (hΦ _),
    ← Category.assoc, mulWith_comp_projectWith τ N (hΦ' _ _)]
  simp only [Category.assoc]

end MainEquivalence

end
