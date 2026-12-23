import Canon.Lemmas.MainEquivalence.Hecke.ChangedColourValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColourMaps
import Canon.Lemmas.MainEquivalence.Hecke.SheavesInTurn

/-!
# Sheaves that act first

A sheaf acts on a module with the same labels, and then further sheaves, among whose labels those of
the module are marked.  The further sheaves and their labels are a functor.  The values are those of
the products of the further sheaves with the first one, and the products act naturally.

## Main results

* `SatakeTheory.SplitsColours.exists_pairs`: natural pairs of colours.
* `SatakeTheory.ColourValues.ActInTurn.restrict`: colours that act in turn, at other objects.
* `SatakeTheory.ColourValues.exists_firstValues`: a colour that acts first.
* `SatakeTheory.SheafColours.exists_firstValues`: a sheaf that acts first.
-/

universe v₁ v₂ u₁ u₂ w u

open CategoryTheory Opposite MonoidalCategory LanglandsStatement TensorPullback

noncomputable section

namespace SatakeTheory

open NewLabels SatakeTheory.MainEquivalence

/-- **Natural pairs of colours** are given by their parts. -/
theorem SplitsColours.exists_pairs {𝒳 𝒜 : Type*} [Category* 𝒳] [Category* 𝒜]
    {P : 𝒳 ⥤ FactorisationOperad.{w}} (hP : SplitsColours P)
    (Z : 𝒜 ⥤ NewLabels.{w} 0 × NewLabels.{w} 0) {A B : 𝒜 ⥤ 𝒳}
    (hA : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (colour.map (Z.map f).1) (A.map f))
    (hB : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift (colour.map (Z.map f).2) (B.map f)) :
    ∃ (K : 𝒜 ⥤ 𝒳) (k₁ : K ⟶ A) (k₂ : K ⟶ B),
      (∀ {a b : 𝒜} (f : a ⟶ b),
        P.IsHomLift ((NewLabels.besideColour ⋙ LabelledOperator.colours).map (Z.map f)) (K.map f)) ∧
      (∀ a, P.IsStronglyCocartesian (keepLabels.app (Z.obj a)) (k₁.app a)) ∧
      ∀ a, P.IsStronglyCocartesian (keepFurther.app (Z.obj a)) (k₂.app a) := by
  choose T x y hx hy using fun a => hP.exists_parts (Z.obj a)
    (IsHomLift.domain_eq P (colour.map (Z.map (𝟙 a)).1) (A.map (𝟙 a)))
    (IsHomLift.domain_eq P (colour.map (Z.map (𝟙 a)).2) (B.map (𝟙 a)))
  have h₁ {a b : 𝒜} (f : a ⟶ b) : P.IsHomLift
      ((NewLabels.besideColour ⋙ LabelledOperator.colours).map (Z.map f) ≫ keepLabels.app _)
        (x a ≫ A.map f) := by
    have := hA f
    have := (hx a).toIsHomLift
    rw [keepLabels.naturality]
    exact inferInstanceAs (P.IsHomLift (keepLabels.app (Z.obj a) ≫ colour.map (Z.map f).1) _)
  have h₂ {a b : 𝒜} (f : a ⟶ b) : P.IsHomLift
      ((NewLabels.besideColour ⋙ LabelledOperator.colours).map (Z.map f) ≫ keepFurther.app _)
        (y a ≫ B.map f) := by
    have := hB f
    have := (hy a).toIsHomLift
    rw [keepFurther.naturality]
    exact inferInstanceAs (P.IsHomLift (keepFurther.app (Z.obj a) ≫ colour.map (Z.map f).2) _)
  choose t ht hu using fun {a b : 𝒜} (f : a ⟶ b) =>
    hP.existsUnique (hx b) (hy b)
      ((NewLabels.besideColour ⋙ LabelledOperator.colours).map (Z.map f)) (h₁ f) (h₂ f)
  refine ⟨{
    obj := T
    map := t
    map_id := fun a => ?_
    map_comp := fun {a b c} f g => ?_ }, ⟨x, fun a b f => (ht f).2.1⟩, ⟨y, fun a b f => (ht f).2.2⟩,
      fun f => (ht f).1, hx, hy⟩
  · refine (hu (𝟙 a) _ ⟨?_, ?_, ?_⟩).symm
    · rw [Z.map_id, CategoryTheory.Functor.map_id]
      exact IsHomLift.id (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ (hx a).toIsHomLift)
    · rw [Category.id_comp, A.map_id, Category.comp_id]
    · rw [Category.id_comp, B.map_id, Category.comp_id]
  · have := (ht f).1
    have := (ht g).1
    refine (hu (f ≫ g) _ ⟨?_, ?_, ?_⟩).symm
    · rw [Z.map_comp, CategoryTheory.Functor.map_comp]
      infer_instance
    · rw [Category.assoc, (ht g).2.1, ← Category.assoc, (ht f).2.1, Category.assoc, A.map_comp]
    · rw [Category.assoc, (ht g).2.2, ← Category.assoc, (ht f).2.2, Category.assoc, B.map_comp]

section

variable {𝒳 𝒴 𝒜 ℬ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒜] [Category* ℬ]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}
  {X₃ X₁ X₂ X Y₁ Y : 𝒜 ⥤ PlainOperator.{w}} {β₁ : X₁ ⟶ Y₁} {β₂ : X₂ ⟶ Y} {β : X ⟶ Y}
  {V C T : 𝒜 ⥤ 𝒳} {M M₁ N N' : 𝒜 ⥤ 𝒴} {v₁ : ColourValues P P' c β₁ V M M₁}
  {v₂ : ColourValues P P' c β₂ C M₁ N} {v : ColourValues P P' c β T M N'} {π : X₃ ⟶ X₁}
  {α : X₃ ⟶ X₂} {κ : X₃ ⟶ X} {K : 𝒜 ⥤ 𝒳} {k₁ : K ⟶ V} {k₂ : K ⟶ C} {k : K ⟶ T} {i : N ≅ N'}

/-- Colours act in turn at the objects of another category. -/
theorem ColourValues.ActInTurn.restrict (h : v₁.ActInTurn v₂ v π α κ k₁ k₂ k i) (G : ℬ ⥤ 𝒜) :
    (v₁.restrict G).ActInTurn (v₂.restrict G) (v.restrict G) (Functor.whiskerLeft G π)
      (Functor.whiskerLeft G α) (Functor.whiskerLeft G κ) (Functor.whiskerLeft G k₁)
      (Functor.whiskerLeft G k₂) (Functor.whiskerLeft G k) (Functor.isoWhiskerLeft G i) := by
  obtain ⟨W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, e₃, m₁, m₂, m₃, e⟩ := h
  exact ⟨G ⋙ W, Functor.whiskerLeft G t, Functor.isoWhiskerLeft G γ, Functor.whiskerLeft G g₁,
    Functor.whiskerLeft G g₂, Functor.whiskerLeft G g, fun _ => ht _, fun _ => hγ _, fun _ => hg₁ _,
    fun _ => hg₂ _, fun _ => hg _, congrArg (Functor.whiskerLeft G) e₁,
    congrArg (Functor.whiskerLeft G) e₂, congrArg (Functor.whiskerLeft G) e₃,
    congrArg (Functor.whiskerLeft G) m₁, congrArg (Functor.whiskerLeft G) m₂,
    congrArg (Functor.whiskerLeft G) m₃, congrArg (Functor.whiskerLeft G) e⟩

/-- The values of colours that act in turn are values of their product. -/
theorem ColourValues.ActInTurn.exists_values (h : v₁.ActInTurn v₂ v π α κ k₁ k₂ k i)
    (hi : ∀ a, P'.IsHomLift (𝟙 (Y.obj a)) (i.hom.app a)) :
    ∃ v' : ColourValues P P' c β T M N, v₁.ActInTurn v₂ v' π α κ k₁ k₂ k (Iso.refl N) := by
  have hT (a : 𝒜) : P.IsHomLift (𝟙 (X.obj a).points) ((Iso.refl T).hom.app a) :=
    IsHomLift.id (@IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ _ _ (v.isHomLift_colour a))
  have hi' (a : 𝒜) : P'.IsHomLift (𝟙 (Y.obj a)) (i.symm.hom.app a) :=
    @IsHomLift.lift_id_inv _ _ _ _ P' _ _ _ (i.app a) (hi a)
  obtain ⟨W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, e₃, m₁, m₂, m₃, e⟩ := h
  refine ⟨v.ofIso (Iso.refl T) hT i.symm hi', W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, ?_,
    m₁, m₂, m₃, ?_⟩
  · exact (congrArg (Functor.whiskerRight g c ≫ ·) (Category.comp_id v.colour.hom)).trans e₃
  · refine Eq.trans ?_ ((congrArg (· ≫ i.inv) e).trans (Category.assoc _ _ _))
    simp

end

variable {𝒜 𝒞 𝒳 𝒴 : Type*} [Category* 𝒜] [Category* 𝒞] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r : ℕ}
  {Q : 𝒜 ⥤ NewLabels.{u + 1} (r + 1)} {A : 𝒳} {C T K : 𝒜 ⥤ 𝒳} {M M' : 𝒞 ⥤ 𝒴} {N : 𝒜 × 𝒞 ⥤ 𝒴}

/-- **A colour that acts first**: the values of further colours are those of their products with
it. -/
theorem ColourValues.exists_firstValues (hc : IsColouring P P' c)
    (hM' : ∀ {a b : 𝒞} (f : a ⟶ b),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (M'.map f))
    (hT : ∀ {a b : 𝒜} (f : a ⟶ b),
      P.IsHomLift (NewLabels.colour.map ((forgetMarks (r + 1)).map (Q.map f))) (T.map f))
    (v : ColourValues P P' c (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ Q)
      (actMarked (r + 1))) (CategoryTheory.Prod.fst _ _ ⋙ C) (CategoryTheory.Prod.snd _ _ ⋙ M) N)
    (v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒞).obj A) M' M)
    (hK : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift ((markedPairs r).map (Q.map f)) (K.map f))
    {k₁ : K ⟶ (Functor.const _).obj A} {k₂ : K ⟶ C} {k : K ⟶ T}
    (hk₁ : ∀ a, P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj (Q.obj a))) (k₁.app a))
    (hk₂ : ∀ a, P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj (Q.obj a))) (k₂.app a))
    (hk : ∀ a, P.IsStronglyCocartesian ((joinMarked r).app (Q.obj a)) (k.app a)) :
    ∃ v' : ColourValues P P' c (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ Q)
        (actMarked (r + 1))) (CategoryTheory.Prod.fst _ _ ⋙ T) (CategoryTheory.Prod.snd _ _ ⋙ M') N,
      ColourValues.ActInTurn (v₁.restrict (CategoryTheory.Prod.snd 𝒜 𝒞)) v v'
        (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ Q) (keepFirstMarked r))
        (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ Q) (actFirstMarked r))
        (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ Q)
          (Functor.whiskerRight (joinMarked r) (PlainOperator.besideLabels (r + 1))))
        (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞) k₁)
        (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞) k₂)
        (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞) k) (Iso.refl _) := by
  obtain ⟨N₀, ⟨v₀⟩⟩ := hc.exists_colourValues
    (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ Q) (actMarked (r + 1)))
    (F := CategoryTheory.Prod.fst _ _ ⋙ T) (M := CategoryTheory.Prod.snd _ _ ⋙ M')
    (fun f => hT f.1) fun f => ⟨𝟙 _, (PlainOperator.besideLabels_map_comp_toModule
      (NewLabels.colour.map ((forgetMarks (r + 1)).map (Q.map f.1))) (r + 1)).trans
        (Category.comp_id _).symm, hM' f.2⟩
  obtain ⟨i, hi, h⟩ := ColourValues.exists_actInTurn_marked hc
    (Q := CategoryTheory.Prod.fst _ 𝒞 ⋙ Q) (v₁.restrict (CategoryTheory.Prod.snd _ _)) v v₀
    (fun f => hM' f.2)
    (K := CategoryTheory.Prod.fst _ _ ⋙ K) (fun f => hK f.1) (k₁ := Functor.whiskerLeft _ k₁)
    (k₂ := Functor.whiskerLeft _ k₂) (k := Functor.whiskerLeft _ k) (fun a => hk₁ a.1)
    (fun a => hk₂ a.1) fun a => hk a.1
  exact h.exists_values hi

/-- Sheaves act in turn as their product if one pair of them does. -/
theorem SheafColours.actInTurn_of_pair {𝒞 𝒳 𝒴 : Type*} [Category* 𝒞] [Category* 𝒳] [Category* 𝒴]
    {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r : ℕ}
    {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
    [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
    {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
    {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
    {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
    (K : SheafColours P F Y first second) {Q : NewLabels.{u + 1} (r + 1)}
    {A : 𝒜 (Y.obj (op ⟨r, Fin.elim0⟩))} {B C : 𝒜 (Y.obj (op ((forgetMarks (r + 1)).obj Q)))}
    {e : (F.map (Y.map ((joinMarks r).app Q).op)).obj
      ((F.map (second.app (op ((withFirst r).obj Q)))).obj B ⊗
        (F.map (first.app (op ((withFirst r).obj Q)))).obj A) ≅ C}
    {M M₁ N N' : 𝒞 ⥤ 𝒴} {v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) M M₁}
    {v₂ : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (actMarked (r + 1)))
      ((Functor.const 𝒞).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj B)) M₁ N}
    {v : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (actMarked (r + 1)))
      ((Functor.const 𝒞).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj C)) M N'}
    {i : N ≅ N'} (hP : SplitsColours P) {T : 𝒳} {a : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj A}
    {b : T ⟶ (K.colour ((forgetMarks (r + 1)).obj Q)).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)) a)
    (hb : P.IsStronglyCocartesian
      (keepFurther.app (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)) b)
    (h : v₁.ActInTurn v₂ v (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (keepFirstMarked r))
      (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (actFirstMarked r))
      (Functor.whiskerLeft ((Functor.const 𝒞).obj Q)
        (Functor.whiskerRight (joinMarked r) (PlainOperator.besideLabels (r + 1))))
      ((Functor.const 𝒞).map a) ((Functor.const 𝒞).map b)
      ((Functor.const 𝒞).map (K.join e ha hb)) i) : K.ActInTurn e v₁ v₂ v i := by
  intro T' a' b' ha' hb'
  obtain ⟨φ, hφ, h₁, h₂⟩ := hP.exists_iso ha hb ha' hb'
  refine h.of_iso ((Functor.const 𝒞).mapIso φ) (fun _ => hφ) ?_ ?_ ?_
  · exact ((Functor.const 𝒞).map_comp _ _).symm.trans (congrArg _ h₁)
  · exact ((Functor.const 𝒞).map_comp _ _).symm.trans (congrArg _ h₂)
  · have h₃ := K.fuse_naturality ha hb ha' hb' (f := 𝟙 A) (g := 𝟙 B) (k := φ.hom)
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id, h₁])
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id, h₂])
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id,
      CategoryTheory.Functor.map_id, Category.comp_id] at h₃
    exact ((Functor.const 𝒞).map_comp _ _).symm.trans (congrArg _
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃.symm)))

end SatakeTheory

namespace SatakeTheory.SheafColours

open NewLabels SatakeTheory.MainEquivalence

variable {𝒱 𝒞 𝒳 𝒴 : Type*} [Quiver 𝒱] [Category* 𝒞] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r : ℕ}
  {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second) {Q : 𝒱 → NewLabels.{u + 1} (r + 1)}
  {A : 𝒜 (Y.obj (op ⟨r, Fin.elim0⟩))} {B C : ∀ a, 𝒜 (Y.obj (op ((forgetMarks (r + 1)).obj (Q a))))}

/-- **A sheaf that acts first**, naturally in the labels and sheaves that act after it: their values
are those of their products with it. -/
theorem exists_firstValues (hP : SplitsColours P) (hc : IsColouring P P' c)
    {q : ∀ {a b : 𝒱}, (a ⟶ b) → (Q b ⟶ Q a)}
    {s : ∀ {a b : 𝒱}, (a ⟶ b) → ((K.colour ((forgetMarks (r + 1)).obj (Q b))).obj (B b) ⟶
      (K.colour ((forgetMarks (r + 1)).obj (Q a))).obj (B a))}
    (hs : ∀ {a b : 𝒱} (i : a ⟶ b),
      P.IsHomLift (NewLabels.colour.map ((forgetMarks (r + 1)).map (q i))) (s i))
    {t : ∀ {a b : 𝒱}, (a ⟶ b) → ((K.colour ((forgetMarks (r + 1)).obj (Q b))).obj (C b) ⟶
      (K.colour ((forgetMarks (r + 1)).obj (Q a))).obj (C a))}
    (ht : ∀ {a b : 𝒱} (i : a ⟶ b),
      P.IsHomLift (NewLabels.colour.map ((forgetMarks (r + 1)).map (q i))) (t i))
    (e : ∀ a, (F.map (Y.map ((joinMarks r).app (Q a)).op)).obj
      ((F.map (second.app (op ((withFirst r).obj (Q a))))).obj (B a) ⊗
        (F.map (first.app (op ((withFirst r).obj (Q a))))).obj A) ≅ C a)
    (he : ∀ {a b : 𝒱} (i : a ⟶ b) {T T' : 𝒳} {a₀ : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj A}
      {b₀ : T ⟶ (K.colour ((forgetMarks (r + 1)).obj (Q b))).obj (B b)}
      (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj (Q b))) a₀)
      (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj (Q b))) b₀)
      {a₁ : T' ⟶ (K.colour ⟨r, Fin.elim0⟩).obj A}
      {b₁ : T' ⟶ (K.colour ((forgetMarks (r + 1)).obj (Q a))).obj (B a)}
      (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj (Q a))) a₁)
      (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj (Q a))) b₁)
      {l : T ⟶ T'} (_ : P.IsHomLift ((markedPairs r).map (q i)) l) (_ : l ≫ a₁ = a₀)
      (_ : l ≫ b₁ = b₀ ≫ s i), K.join (e b) ha₀ hb₀ ≫ t i = l ≫ K.join (e a) ha₁ hb₁)
    {M M' : 𝒞 ⥤ 𝒴} {N}
    (hM' : ∀ {a b : 𝒞} (f : a ⟶ b),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (M'.map f))
    (v : ColourValues P P' c
      (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ pathsOp q) (actMarked (r + 1)))
        (CategoryTheory.Prod.fst _ _ ⋙
          pathsOp (F := fun a => (K.colour ((forgetMarks (r + 1)).obj (Q a))).obj (B a)) s)
        (CategoryTheory.Prod.snd _ _ ⋙ M) N)
    (v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) M' M) :
    ∃ v' : ColourValues P P' c
        (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ pathsOp q) (actMarked (r + 1)))
          (CategoryTheory.Prod.fst _ _ ⋙
            pathsOp (F := fun a => (K.colour ((forgetMarks (r + 1)).obj (Q a))).obj (C a)) t)
          (CategoryTheory.Prod.snd _ _ ⋙ M') N,
      ∀ a : 𝒱, K.ActInTurn (e a) v₁ (v.restrict (CategoryTheory.Prod.sectR (op a : (Paths 𝒱)ᵒᵖ) 𝒞))
        (v'.restrict (CategoryTheory.Prod.sectR (op a : (Paths 𝒱)ᵒᵖ) 𝒞)) (Iso.refl _) := by
  have h {A : 𝒱 → 𝒳} {f : ∀ {a b : 𝒱}, (a ⟶ b) → (A b ⟶ A a)}
      (hA : ∀ a, P.obj (A a) = NewLabels.colour.obj ((forgetMarks (r + 1)).obj (Q a)))
      (hf : ∀ {a b : 𝒱} (i : a ⟶ b),
        P.IsHomLift (NewLabels.colour.map ((forgetMarks (r + 1)).map (q i))) (f i))
      {a b : (Paths 𝒱)ᵒᵖ} (i : a ⟶ b) : P.IsHomLift
        (NewLabels.colour.map ((forgetMarks (r + 1)).map ((pathsOp q).map i)))
          ((pathsOp (F := A) f).map i) :=
    isHomLift_of_toPath (S := pathsOp (F := A) f)
      (T := pathsOp q ⋙ forgetMarks (r + 1) ⋙ NewLabels.colour) (fun a => hA a.unop) (fun i => by
        rw [pathsOp_toPath, Functor.comp_map, Functor.comp_map, pathsOp_toPath]
        exact hf i) i
  obtain ⟨L, k₁, k₂, hL, h₁, h₂⟩ := hP.exists_pairs (pathsOp q ⋙ withFirst r)
    (A := (Functor.const (Paths 𝒱)ᵒᵖ).obj ((K.colour ⟨r, Fin.elim0⟩).obj A))
    (B := pathsOp (F := fun a => (K.colour ((forgetMarks (r + 1)).obj (Q a))).obj (B a)) s)
    (fun _ => (NewLabels.colour.map_id ⟨r, Fin.elim0⟩).symm ▸ IsHomLift.id (K.obj_colour _))
    (h (fun _ => K.obj_colour _) hs)
  let T := pathsOp (F := fun a => (K.colour ((forgetMarks (r + 1)).obj (Q a))).obj (C a)) t
  let κ (a : (Paths 𝒱)ᵒᵖ) : L.obj a ⟶ T.obj a := K.join (e a.unop) (h₁ a) (h₂ a)
  have hκ {a b : 𝒱} (i : a ⟶ b) : L.map (Quiver.Hom.op (V := Paths 𝒱) i.toPath) ≫ κ (op a) =
      κ (op b) ≫ T.map (Quiver.Hom.op (V := Paths 𝒱) i.toPath) := by
    have n₁ := k₁.naturality (Quiver.Hom.op (V := Paths 𝒱) i.toPath)
    have n₂ := k₂.naturality (Quiver.Hom.op (V := Paths 𝒱) i.toPath)
    have n : P.IsHomLift
        ((markedPairs r).map ((pathsOp q).map (Quiver.Hom.op (V := Paths 𝒱) i.toPath)))
        (L.map (Quiver.Hom.op (V := Paths 𝒱) i.toPath)) := hL _
    rw [pathsOp_toPath] at n
    rw [pathsOp_toPath] at n₂ ⊢
    exact (he i (h₁ _) (h₂ _) (h₁ _) (h₂ _) n (n₁.trans (Category.comp_id _)) n₂).symm
  obtain ⟨v', h⟩ := ColourValues.exists_firstValues hc hM' (h (fun _ => K.obj_colour _) ht) v v₁ hL
    h₁ h₂ (k := ⟨κ, fun _ _ => comp_map_of_toPath κ hκ⟩) fun a => K.isStronglyCocartesian_join _ _ _
  refine ⟨v', fun a => ?_⟩
  apply K.actInTurn_of_pair hP (h₁ (op a)) (h₂ (op a))
  let G := CategoryTheory.Prod.sectR (op a : (Paths 𝒱)ᵒᵖ) 𝒞
  let φ : G ⋙ CategoryTheory.Prod.fst _ _ ⋙ L ≅ (Functor.const 𝒞).obj (L.obj (op a)) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => congrArg (· ≫ 𝟙 _) (L.map_id _)
  refine (h.restrict G).of_iso φ (fun _ => ?_) ?_ ?_ ?_
  · exact IsHomLift.id (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ (h₁ (op a)).toIsHomLift)
  · ext
    exact Category.id_comp _
  · ext
    exact Category.id_comp _
  · ext
    exact Category.id_comp _

end SatakeTheory.SheafColours

end
