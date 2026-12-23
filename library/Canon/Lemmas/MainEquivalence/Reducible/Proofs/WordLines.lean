import Canon.Lemmas.MainEquivalence.Reducible.ProductArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LineProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ValueForms
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordContractions

/-!
# Direct images of words with the characters of a Levi subgroup

Let `χ n` be the powers of a character and `W n` labels with forms on `χ n ⊠ W n` that factor over
projections of the labels.  Then the contractions of the inverse images of words with these forms
are the projections of the words, times the values of `χ n` at `x`.  These products are words with a
further factor.

## Main definitions and results

* `MainEquivalence.exists_valueForm_eq`: values of forms that factor.
* `MainEquivalence.lineStep`: the values of characters of neighbouring degrees.
* `MainEquivalence.exists_wordLines`: products of lines with words, and their direct images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

open LabelWord

/-- Objects with an invertible factor are invertible. -/
theorem isEquivalence_tensorLeft_of_step {C : Type*} [Category* C] [MonoidalCategory C] {A A' l : C}
    [(tensorLeft l).IsEquivalence] (e : A' ⊗ l ≅ A) [(tensorLeft A).IsEquivalence] :
    (tensorLeft A').IsEquivalence := by
  have : (tensorLeft l ⋙ tensorLeft A').IsEquivalence := Functor.isEquivalence_of_iso
    ((tensoringLeft C).mapIso e.symm ≪≫ tensorLeftTensor A' l)
  exact Functor.isEquivalence_of_comp_left (tensorLeft l) _

section Values

variable {A W D T D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* W] [MonoidalCategory W] [BraidedCategory W] [Category* D] [Category* T] [Category* D']
  [Category* T'] {E : A ⥤ W} [E.Braided] {F' : D' ⥤ A} {G' : T' ⥤ A} {d : D' ⥤ D} {t : T' ⥤ T}
  {q : D ⥤ W} {r : T ⥤ W} (ω : F' ⋙ E ≅ d ⋙ q) (θ : G' ⋙ E ≅ t ⋙ r)

/-- Values of forms that factor, for monoidal functors. -/
theorem exteriorIso_inv_comp {K : T'} {Y : D'} {l : A} (f : F'.obj Y ⟶ l)
    (φ : G'.obj K ⊗ l ⟶ 𝟙_ A) : (exteriorIso ω θ K Y).inv ≫ E.map (_ ◁ f ≫ φ) ≫ η E =
      _ ◁ (ω.inv.app Y ≫ E.map f) ≫ θ.inv.app K ▷ _ ≫ μ E _ _ ≫ E.map φ ≫ η E := by
  simp only [exteriorIso, Iso.trans_inv, tensorIso_inv, Iso.symm_inv, Iso.app_inv,
    Functor.Monoidal.μIso_hom, MonoidalCategory.tensorHom_def', Functor.map_comp, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (μ_natural_right_assoc E _ f _).symm).trans
    (whisker_exchange_assoc (θ.inv.app K) (E.map f) _).symm)

end Values

section Lines

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {BG BM BL : Prestack k} {b : BM ⟶ BG} {m : BM ⟶ BL}

/-- **Values of forms that factor.** -/
theorem exists_valueForm_eq {χ : ColoursQCoh hm BL} {A : ColoursQCoh hm BG} {l : ColoursQCoh hm BM}
    (θ : (pullbackColourMap hm b).obj A ⟶ l) (φ : (pullbackColourMap hm m).obj χ ⊗ l ≅ 𝟙_ _) :
    ∃ e : pulledValue x m χ ⊗ (pullbackColourMap hm (evaluationAt x BM)).obj l ≅ 𝟙_ _,
      valueForm x m b (_ ◁ θ ≫ φ.hom) = _ ◁ (eqToHom (colourPullback_obj_comm
        (localSystemsMap_comp_evaluationAt x b) _) ≫
          (pullbackColourMap hm (evaluationAt x BM)).map θ) ≫ e.hom := by
  let E := pullbackColourMap hm (evaluationAt x BM)
  refine ⟨whiskerRightIso ((evaluationIso x m).app χ).symm _ ≪≫ Functor.Monoidal.μIso E _ _ ≪≫
    E.mapIso φ ≪≫ (Functor.Monoidal.εIso E).symm, ?_⟩
  obtain ⟨q, hq⟩ := exists_evaluationIso_app (hm := hm) x b A
  have h : (evaluationIso (hm := hm) x b).inv.app A = eqToHom (colourPullback_obj_comm
      (localSystemsMap_comp_evaluationAt x b) _) := by
    rw [← cancel_epi ((evaluationIso x b).hom.app A), Iso.hom_inv_id_app, hq]
    simp
  rw [← h]
  exact exteriorIso_inv_comp _ _ θ φ.hom

variable {χ : ℕ → ColoursQCoh hm BL} (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (i : 𝟙_ _ ≅ χ 0)
  {l : ColoursQCoh hm (localSystems X BM)} (e₁ : pulledValue x m (χ 1) ⊗ l ≅ 𝟙_ _)

/-- **The values of characters of neighbouring degrees.** -/
def lineStep (n : ℕ) : pulledValue x m (χ (n + 1)) ⊗ l ≅ pulledValue x m (χ n) :=
  lineContraction (pullbackColourMap hm (localSystemsMap X m)) (Functor.Monoidal.μIso _ _ _ ≪≫
    (pullbackColourMap hm (evaluationAt x BL)).mapIso (p n)) e₁

/-- The value of the character of degree zero. -/
def unitLine : pulledValue x m (χ 0) ≅ 𝟙_ _ :=
  (pullbackColourMap hm (localSystemsMap X m)).mapIso ((pullbackColourMap hm
    (evaluationAt x BL)).mapIso i.symm ≪≫ (Functor.Monoidal.εIso _).symm) ≪≫
      (Functor.Monoidal.εIso _).symm

include p i e₁ in
/-- The values of characters are invertible. -/
theorem isEquivalence_pulledValue : ∀ n, (tensorLeft (pulledValue x m (χ n))).IsEquivalence
  | 0 => Functor.isEquivalence_of_iso ((leftUnitorNatIso _).symm ≪≫
      (tensoringLeft _).mapIso (unitLine (x := x) (m := m) i).symm)
  | n + 1 => by
    have := isEquivalence_pulledValue n
    have : (tensorLeft l).IsEquivalence :=
      isEquivalence_tensorLeft_of_tensorIso (β_ _ _ ≪≫ e₁) e₁
    exact isEquivalence_tensorLeft_of_step (lineStep p e₁ n)

end Lines

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {BG BM BL : Prestack k} {b : BM ⟶ BG} {m : BM ⟶ BL}
  {𝒰 𝒱 : Type*} [Category* 𝒰] [MonoidalCategory 𝒰] [Category* 𝒱] [MonoidalCategory 𝒱]
  {V : 𝒱 ⥤ ColoursQCoh hm BG} [V.Monoidal] {V' : 𝒰 ⥤ ColoursQCoh hm BM} [V'.Monoidal]
  {D : 𝒱 ⥤ 𝒰} [D.Monoidal]
  -- labels of highest weights `n μ`
  {W : ℕ → 𝒱} (π : ∀ n, W 1 ⊗ W n ⟶ W (n + 1)) [∀ n, IsIso (D.map (π n))] (i₀ : W 0 ≅ 𝟙_ 𝒱)
  {K : ℕ → 𝒰} (κ : ∀ n, K (n + 1) ⊗ D.obj (W 1) ≅ K n) (k₀ : K 0 ≅ 𝟙_ 𝒰)
  -- characters
  {χ : ℕ → ColoursQCoh hm BL} (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (i : 𝟙_ _ ≅ χ 0)

section Factor

variable (e₁ : pulledValue x m (χ 1) ⊗ (pullbackColourMap hm (evaluationAt x BM)).obj
  (V'.obj (D.obj (W 1))) ≅ 𝟙_ _) (N : ℕ)

include π i₀ κ k₀ p i e₁ in
/-- The values of the character and the label of degree `N`. -/
theorem nonempty_pulledValue_tensor_iso : Nonempty (pulledValue x m (χ N) ⊗
    (pullbackColourMap hm (evaluationAt x BM)).obj (V'.obj (D.obj (W N))) ≅
      (pullbackColourMap hm (evaluationAt x BM)).obj (V'.obj (K 0))) := by
  let E := V' ⋙ pullbackColourMap hm (evaluationAt x BM)
  have : (tensorLeft (E.obj (D.obj (W 1)))).IsEquivalence :=
    isEquivalence_tensorLeft_of_tensorIso (β_ _ _ ≪≫ e₁) e₁
  have : (tensorRight (E.obj (D.obj (W 1)))).IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight _)
  obtain ⟨y, -, -⟩ := exists_lineIsos (l := E.obj (D.obj (W 1)))
    (A := fun n => pulledValue x m (χ n)) (B := fun n => E.obj (K n)) (lineStep p e₁)
    (fun n => Functor.Monoidal.μIso E (K (n + 1)) (D.obj (W 1)) ≪≫ E.mapIso (κ n))
    (unitLine i ≪≫ Functor.Monoidal.εIso E ≪≫ E.mapIso k₀.symm)
  exact ⟨whiskerRightIso (y N) _ ≪≫ Functor.Monoidal.μIso E (K N) (D.obj (W N)) ≪≫
    E.mapIso (labelContraction D π i₀ κ (Nat.zero_add N))⟩

end Factor

variable [IsProper X.hom] [D.Full] (hK : ∀ n, (tensorLeft (K n)).Full)
  -- projections of words
  (τ : V ⋙ pullbackColourMap hm b ⟶ D ⋙ V') {Φ : ∀ a : LabelWord x 𝒱,
    (pullbackColourMap hm (localSystemsMap X b)).obj (a.sheaf V) ⟶ a.sheaf (D ⋙ V')}
  (hΦ : ∀ {a a' : LabelWord x 𝒱} (i : a ⟶ a'), (pullbackColourMap hm (localSystemsMap X b)).map
    (Hom.value (V := V) i) ≫ Φ a' = Φ a ≫ Hom.value (V := D ⋙ V') i)
  (hΦ' : ∀ (L : 𝒱) (a : LabelWord x 𝒱), (pullbackColourMap hm (localSystemsMap X b)).map
    (multiplyWord x V (𝟭 _) L _ _ _).hom ≫ Φ ((mul L).obj a) =
      δ (pullbackColourMap hm (localSystemsMap X b)) _ _ ≫ (projectValue x τ L ⊗ₘ Φ a) ≫
        (multiplyWord x (D ⋙ V') (𝟭 _) L _ _ _).hom)
  -- forms
  {φ : ∀ n, (pullbackColourMap hm m).obj (χ n) ⊗ (pullbackColourMap hm b).obj (V.obj (W n)) ⟶ 𝟙_ _}
  (hφ : ∀ n, exteriorMul _ _ (p n).hom (μ V _ _ ≫ V.map (π n)) ≫ φ (n + 1) =
    (φ 1 ⊗ₘ φ n) ≫ (λ_ _).hom) [IsIso (φ 0)]
  {e₁ : pulledValue x m (χ 1) ⊗ (pullbackColourMap hm (evaluationAt x BM)).obj
    (V'.obj (D.obj (W 1))) ≅ 𝟙_ _}
  (he₁ : valueForm x m b (φ 1) = _ ◁ projectValue x τ (W 1) ≫ e₁.hom) (N : ℕ)
  -- direct images
  {R : ColoursQCoh hm (localSystems X BM) ⥤ ColoursQCoh hm (localSystems X BG)}
  (aR : pullbackColourMap hm (localSystemsMap X b) ⊣ R) {Q : ℕ → ColoursQCoh hm (localSystems X BG)}
  {ε : ∀ n, (pullbackColourMap hm (localSystemsMap X b)).obj (Q n) ⟶ pulledValue x m (χ n)}
  {P : ∀ (w : ℕ) {M : ColoursQCoh hm (localSystems X BM)}
    {B : ℕ → ColoursQCoh hm (localSystems X BG)},
    (∀ n, (pullbackColourMap hm (evaluationAt x BG)).obj (V.obj (W 1)) ⊗ B n ⟶ B (n + 1)) →
      (∀ n, Q (N + (w + n)) ⊗ B n ⟶ R.obj M) → Prop}
  {P₁ : ℕ → ColoursQCoh hm (localSystems X BG) → Prop}
  {P₂ : MorphismProperty (ColoursQCoh hm (localSystems X BM))} [P₂.RespectsIso]
  (hQ : ∀ (w : ℕ) {Y : ColoursQCoh hm (localSystems X BG)} {M : ColoursQCoh hm (localSystems X BM)}
    (f : pulledValue x m (χ (N + w)) ⊗ (pullbackColourMap hm (localSystemsMap X b)).obj Y ⟶ M),
    P₁ (N + w) Y → P₂ f → ∀ {B : ℕ → ColoursQCoh hm (localSystems X BG)}
      (β : ∀ n, (pullbackColourMap hm (evaluationAt x BG)).obj (V.obj (W n)) ⊗ Y ≅ B n)
      {s : ∀ n, (pullbackColourMap hm (evaluationAt x BG)).obj (V.obj (W 1)) ⊗ B n ⟶ B (n + 1)},
      (∀ n, _ ◁ (β n).hom ≫ s n = (α_ _ _ _).inv ≫ (μ (pullbackColourMap hm (evaluationAt x BG))
        _ _ ≫ (pullbackColourMap hm (evaluationAt x BG)).map (μ V _ _ ≫ V.map (π n))) ▷ Y ≫
          (β (n + 1)).hom) →
      P w s fun n => productArrow aR (ε (N + (w + n)))
        (_ ◁ (pullbackColourMap hm (localSystemsMap X b)).map (β n).inv ≫
          contraction (pullbackColourMap hm (localSystemsMap X m))
            (pullbackColourMap hm (localSystemsMap X b))
              (chainIso (pullbackColourMap hm (evaluationAt x BL)) p i
                (K := fun n => (pullbackColourMap hm (evaluationAt x BL)).obj (χ (N + (w + n))))
                  (fun n => Functor.Monoidal.μIso _ _ _ ≪≫
                    (pullbackColourMap hm (evaluationAt x BL)).mapIso (p (N + (w + n)))) n).hom
                      (valueForm x m b (φ n)) Y ≫ f))
  -- words of degree `w`
  {E : ℕ → LabelWord x 𝒱 → Prop} (h₂ : ∀ {w a}, E w a → P₁ (N + w) ((sheavesWith V (W N)).obj a))
  (h₃ : ∀ {w a}, E w a → P₂ (pulledValue x m (χ (N + w)) ◁
    projectWith τ Φ (W N) ((mul (W 0)).obj a)))

include i₀ k₀ i hK hΦ hΦ' hφ he₁ hQ h₂ h₃ in
/-- **Products of lines with words, and their direct images.** -/
theorem exists_wordLines [∀ n, IsSplitEpi (π n)] :
    ∃ u : ∀ {w n d : ℕ}, w + n = d → ∀ a : LabelWord x 𝒱,
      (pulledValue x m (χ (N + d)) ⊗ (sheavesWith (D ⋙ V') (W N)).obj ((mul (W n)).obj a) ≅
        a.twist V' D (K w)),
    (∀ {w n d : ℕ} (h : w + n = d) (a : LabelWord x 𝒱), pulledValue x m (χ (N + (d + 1))) ◁
      ((mulWith (D ⋙ V') (W N) (W 1) ((mul (W n)).obj a)).hom ≫
        (sheavesWith (D ⋙ V') (W N)).map (mulHom (π n) a)) ≫
          (u (n := n + 1) (d := d + 1) (congrArg (· + 1) h) a).hom =
            (α_ _ _ _).inv ≫ (lineStep p e₁ (N + d)).hom ▷ _ ≫ (u h a).hom) ∧
    (∀ {w n d : ℕ} (h : w + n = d) {a a' : LabelWord x 𝒱} (i : a ⟶ a'),
      pulledValue x m (χ (N + d)) ◁ (sheavesWith (D ⋙ V') (W N)).map ((mul (W n)).map i) ≫
        (u h a').hom = (u h a).hom ≫ Hom.twist (K w) i) ∧
    (∀ {w n d : ℕ} (h : w + (n + 1) = d) (h' : w + 1 + n = d) (a : LabelWord x 𝒱),
      ∃ i : (mul (W n)).obj ((mul (W 1)).obj a) ⟶ (mul (W (n + 1))).obj a,
        pulledValue x m (χ (N + d)) ◁ (sheavesWith (D ⋙ V') (W N)).map i ≫ (u h a).hom =
          (u h' ((mul (W 1)).obj a)).hom ≫ (a.absorb V' D (κ w)).hom) ∧
    ∀ {w : ℕ} {a : LabelWord x 𝒱}, E w a →
      P w (fun n => (mulWith V (W N) (W 1) ((mul (W n)).obj a)).hom ≫
        (sheavesWith V (W N)).map (mulHom (π n) a)) fun n => aR.homEquiv _ _ (δ _ _ _ ≫
          (ε (N + (w + n)) ⊗ₘ projectWith τ Φ (W N) ((mul (W n)).obj a)) ≫
            (u (Eq.refl (w + n)) a).hom) := by
  have : IsIso (valueForm x m b (φ 0)) := by
    unfold valueForm
    infer_instance
  -- the products
  let l := (pullbackColourMap hm (evaluationAt x BM)).obj (V'.obj (D.obj (W 1)))
  have : (tensorLeft l).IsEquivalence := isEquivalence_tensorLeft_of_tensorIso (β_ _ _ ≪≫ e₁) e₁
  have : (tensorRight l).IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight _)
  obtain ⟨g₀⟩ := nonempty_pulledValue_tensor_iso (V' := V') π i₀ κ k₀ p i e₁ N
  obtain ⟨u, hu, hu'⟩ := exists_twistIsos V' D π i₀ κ hK (W N)
    (χ := fun d => pulledValue x m (χ (N + d))) (fun d => lineStep p e₁ (N + d)) g₀
  refine ⟨u, hu, hu'.1, hu'.2, fun {w a} ha => ?_⟩
  -- their direct images
  obtain ⟨f, j, hf, hf'⟩ := exists_wordContraction_eq (BL := BL) τ Φ (W N) p i
    (K := fun n => (pullbackColourMap hm (evaluationAt x BL)).obj (χ (N + (w + n))))
    (fun n => Functor.Monoidal.μIso _ _ _ ≪≫
      (pullbackColourMap hm (evaluationAt x BL)).mapIso (p (N + (w + n))))
    (e := fun n => valueForm x m b (φ n))
    (fun n => exteriorMul_comp_value (evaluationIso x b) (evaluationIso x m) (hφ n))
    he₁ hΦ hΦ' a
    (M := a.twist V' D (K w)) (u := fun n => (u (Eq.refl (w + n)) a).hom)
    (fun n => hu (Eq.refl (w + n)) a)
  have h := hQ w f (h₂ ha) (by
    rw [hf]
    exact (P₂.cancel_left_of_respectsIso _ _).2 ((P₂.cancel_right_of_respectsIso _ _).2 (h₃ ha)))
    (fun n => mulWith V (W N) (W n) a) (s := fun n =>
      (mulWith V (W N) (W 1) ((mul (W n)).obj a)).hom ≫ (sheavesWith V (W N)).map (mulHom (π n) a))
    (fun n => mulWith_step (π n) a)
  refine Eq.mp (congrArg (P w _) (funext fun n => ?_)) h
  rw [hf' n, productArrow, MonoidalCategory.tensorHom_def, Category.assoc]

end MainEquivalence

end
