import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWord
import Canon.Lemmas.MainEquivalence.Reducible.TwistedValues

/-!
# Words with a further factor

Let each label at a point of a curve be the product of an object `K n` with a label that comes from
another category.  Isomorphisms of the values of two functors at the words with the further factor
`K n` at the point that are natural and do not change from `n` to `n + 1` give isomorphisms at all
words.

## Main definition and result

* `MainEquivalence.LabelWord.twist`: the sheaf of a word with a further factor at the point.
* `MainEquivalence.agreeOnCompactWords_of_twists`: the functors agree on the words with compact
  crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.OplaxMonoidal
  SatakeTheory.MainEquivalence

open SatakeTheory.Tori (entryPoint)

namespace MainEquivalence

/-- Composites with maps of a functor. -/
private theorem map_comp_square {𝒵 𝒮 : Type*} [Category* 𝒵] [Category* 𝒮] (G : 𝒵 ⥤ 𝒮)
    {A A₁ A₂ A₃ : 𝒵} {S T : 𝒮} {a : A ⟶ A₂} {a' : A ⟶ A₁} {b : A₁ ⟶ A₂} {c : A₁ ⟶ A₃} {d : A ⟶ A₃}
    {w : G.obj A₂ ⟶ S} {y : S ⟶ T} {z : G.obj A₃ ⟶ T} (h₁ : a = a' ≫ b)
    (h : (G.map b ≫ w) ≫ y = G.map c ≫ z) (h₂ : a' ≫ c = d) :
    (G.map a ≫ w) ≫ y = G.map d ≫ z := by
  subst h₁ h₂
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  rw [h]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒰 𝒱 : Type*} [Category* 𝒰] [Category* 𝒱]

/-- Maps of words with a map of crystals are natural. -/
theorem crystalMap_naturality {V : 𝒰 ⥤ sheafColours B} {D : 𝒱 ⥤ 𝒰} {m n : ℕ}
    {f : pointTuples X m ⟶ pointTuples X n} {L₁ L₂ : 𝒰 × (Fin m → 𝒱)} {L₁' L₂' : 𝒰 × (Fin n → 𝒱)}
    {a : L₁ ⟶ L₂} {b : L₁' ⟶ L₂'}
    {φ₁ : (wordValues x V D m).obj L₁ ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V D n).obj L₁')}
    {φ₂ : (wordValues x V D m).obj L₂ ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V D n).obj L₂')}
    (h : (wordValues x V D m).map a ≫ φ₂ = φ₁ ≫ (colourPullback (prod.map (𝟙 _) f)).map
      ((wordValues x V D n).map b)) {C : sheafColours (pointTuples X m)}
    {P : sheafColours (pointTuples X n)} (g : C ⟶ (colourPullback f).obj P) :
    crystalMap φ₁ g ≫ (labelWords x V D n).map (Prod.mkHom b (𝟙 P)) =
      (labelWords x V D m).map (Prod.mkHom a (𝟙 C)) ≫ crystalMap φ₂ g := by
  have h₁ := wordMap_naturality h (𝟙 P)
  have h₂ : Prod.mkHom (𝟙 L₁) g ≫ Prod.mkHom a ((colourPullback f).map (𝟙 P)) =
      Prod.mkHom a (𝟙 C) ≫ Prod.mkHom (𝟙 L₂) g :=
    Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) ((congrArg (g ≫ ·)
      (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  unfold crystalMap
  rw [Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact ((labelWords x V D m).map_comp _ _).symm.trans ((congrArg (labelWords x V D m).map h₂).trans
    ((labelWords x V D m).map_comp _ _))

variable [MonoidalCategory 𝒰] [MonoidalCategory 𝒱] (V : 𝒰 ⥤ sheafColours B) (D : 𝒱 ⥤ 𝒰) (K : 𝒰)

namespace LabelWord

/-- The sheaf of a word, with a further factor `K` at `x`. -/
def twist (a : LabelWord x 𝒱) : sheafColours (localSystems X B) :=
  (labelWords x V D a.length).obj ((K ⊗ D.obj a.labels.1, a.labels.2), a.crystal)

variable [V.Monoidal] [D.Monoidal]

variable {V D} in
/-- The map of sheaves of a map of words, with a further factor `K` at `x`. -/
def Hom.twist : {a b : LabelWord x 𝒱} → a.Hom b → (a.twist V D K ⟶ b.twist V D K)
  | _, _, .map f => (labelWords x V D _).map (Prod.mkHom (Prod.mkHom (K ◁ D.map f.1.1) f.1.2) f.2)
  | _, _, .exchange i hs U W p => crystalMap (exchangeValues x V D i hs (K ⊗ D.obj U) W) p
  | _, _, .move h₀ hf (U' := U') (W₀ := W₀) u W p => (labelWords x V D _).map
      (Prod.mkHom (Prod.mkHom (K ◁ (D.map u ≫ δ D U' W₀) ≫ (α_ _ _ _).inv) (𝟙 W)) p) ≫
        wordMap (moveValues V D h₀ hf (K ⊗ D.obj U') W₀ W) _
  | _, _, .join h₀ hf U W₀ W p => crystalMap (joinValues x V D h₀ hf (K ⊗ D.obj U) W₀ W) p

end LabelWord

variable [V.Monoidal] [D.Monoidal]

section Values

variable {V D K}

/-- Labels that move, with a further factor at `x`. -/
theorem twist_move_comp {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U : 𝒰} {U' : 𝒱}
    (r : K ⊗ D.obj U' ≅ U) (W₀ : 𝒱) (W : Fin n → 𝒱) {C : sheafColours (pointTuples X n)}
    {P : sheafColours (pointTuples X (n + 1))} (g : C ⟶ (colourPullback f).obj P) :
    LabelWord.Hom.twist (V := V) (D := D) K (.move h₀ hf (𝟙 (U' ⊗ W₀)) W g) ≫
        (labelWords x V D (n + 1)).map (Prod.mkHom (Prod.mkHom r.hom
          (𝟙 (Fin.cons W₀ W : Fin (n + 1) → 𝒱))) (𝟙 P)) =
      (labelWords x V D n).map (Prod.mkHom (Prod.mkHom (K ◁ δ D U' W₀ ≫ (α_ _ _ _).inv ≫
        r.hom ▷ D.obj W₀) (𝟙 W)) (𝟙 C)) ≫ crystalMap (moveValues V D h₀ hf U W₀ W) g := by
  have h := crystalMap_naturality
    (moveValues_naturality (V := V) (E := D) h₀ hf r.hom (𝟙 W₀) (𝟙 W)) g
  rw [consHom_id] at h
  have h₁ : Prod.mkHom (Prod.mkHom (K ◁ (D.map (𝟙 (U' ⊗ W₀)) ≫ δ D U' W₀) ≫ (α_ _ _ _).inv)
      (𝟙 W)) g = Prod.mkHom (Prod.mkHom (K ◁ δ D U' W₀ ≫ (α_ _ _ _).inv) (𝟙 W)) (𝟙 C) ≫
        Prod.mkHom (𝟙 _) g := by
    rw [D.map_id, Category.id_comp]
    exact Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
  refine map_comp_square (labelWords x V D n) h₁ h (Prod.ext (Prod.ext ?_ (Category.comp_id _))
    (Category.comp_id _))
  change (K ◁ δ D U' W₀ ≫ (α_ _ _ _).inv) ≫ (r.hom ⊗ₘ D.map (𝟙 W₀)) = _
  rw [D.map_id, tensorHom_id, Category.assoc]

variable {𝒜 : Type*} [Category* 𝒜] {F F' : sheafColours (localSystems X B) ⥤ 𝒜}
  {R : LabelWord x 𝒱 → Prop} (θ : ∀ {a}, R a → (F.obj (a.twist V D K) ≅ F'.obj (a.twist V D K)))
  (hθ : ∀ {a b : LabelWord x 𝒱} (i : a ⟶ b) ha hb, F.map (LabelWord.Hom.twist K i) ≫ (θ hb).hom =
    (θ ha).hom ≫ F'.map (LabelWord.Hom.twist K i))

/-- The value at a word whose label at `x` is the product of `K` with another label. -/
abbrev twistedValue {n : ℕ} {U : 𝒰} {U' : 𝒱} (r : K ⊗ D.obj U' ≅ U) {W : Fin n → 𝒱}
    {C : sheafColours (pointTuples X n)} (h : R ⟨n, (U', W), C⟩) :
    F.obj ((labelWords x V D n).obj ((U, W), C)) ≅ F'.obj ((labelWords x V D n).obj ((U, W), C)) :=
  transportValue ((labelWords x V D n).mapIso (firstIso r W C)) (θ (a := ⟨n, (U', W), C⟩) h)

include hθ

/-- Such values commute with the exchange of neighbouring labels. -/
theorem twistedValue_exchange {n : ℕ} (i : Fin n)
    {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) {U : 𝒰} {U' : 𝒱}
    (r : K ⊗ D.obj U' ≅ U) {W : Fin (n + 1) → 𝒱} {C P : sheafColours (pointTuples X (n + 1))}
    (g : C ⟶ (colourPullback s).obj P) (h : R ⟨n + 1, (U', W), C⟩)
    (h' : R ⟨n + 1, (U', W ∘ exchangeIndex i), P⟩) :
    F.map (crystalMap (exchangeValues x V D i hs U W) g) ≫ (twistedValue θ r h').hom =
      (twistedValue θ r h).hom ≫ F'.map (crystalMap (exchangeValues x V D i hs U W) g) :=
  transportValue_naturality
    (crystalMap_naturality (exchangeValues_naturality i hs r.hom fun _ => 𝟙 _) g)
    (hθ (.exchange i hs U' W g) h h')

/-- Such values commute with labels that move. -/
theorem twistedValue_move {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U : 𝒰} {U' : 𝒱}
    (r : K ⊗ D.obj U' ≅ U) {W₀ : 𝒱} {W : Fin n → 𝒱} {C : sheafColours (pointTuples X n)}
    {P : sheafColours (pointTuples X (n + 1))} (g : C ⟶ (colourPullback f).obj P)
    (h : R ⟨n, (U' ⊗ W₀, W), C⟩) (h' : R ⟨n + 1, (U', Fin.cons W₀ W), P⟩) :
    F.map (crystalMap (moveValues V D h₀ hf U W₀ W) g) ≫ (twistedValue θ r h').hom =
      (twistedValue θ (whiskerLeftIso K (Functor.Monoidal.μIso D U' W₀).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso r _) h).hom ≫
          F'.map (crystalMap (moveValues V D h₀ hf U W₀ W) g) :=
  transportValue_naturality (twist_move_comp h₀ hf r W₀ W g) (hθ (.move h₀ hf (𝟙 _) W g) h h')

/-- Such values commute with labels that come together. -/
theorem twistedValue_join {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U : 𝒰} {U' : 𝒱}
    (r : K ⊗ D.obj U' ≅ U) {W₀ : 𝒱} {W : Fin (n + 1) → 𝒱} {C : sheafColours (pointTuples X (n + 1))}
    {P : sheafColours (pointTuples X (n + 2))} (g : C ⟶ (colourPullback f).obj P)
    (h : R ⟨n + 1, (U', Fin.cons (W₀ ⊗ W 0) fun j => W j.succ), C⟩)
    (h' : R ⟨n + 2, (U', Fin.cons W₀ W), P⟩) :
    F.map (crystalMap (joinValues x V D h₀ hf U W₀ W) g) ≫ (twistedValue θ r h').hom =
      (twistedValue θ r h).hom ≫ F'.map (crystalMap (joinValues x V D h₀ hf U W₀ W) g) := by
  refine transportValue_naturality ?_ (hθ (.join h₀ hf U' W₀ W g) h h')
  have e := crystalMap_naturality (joinValues_naturality (x := x) (V := V) (E := D) h₀ hf r.hom
    (𝟙 W₀) fun j => 𝟙 (W j)) g
  have e₁ : consHom (𝟙 W₀ ⊗ₘ 𝟙 (W 0)) (fun j : Fin n => 𝟙 (W j.succ)) = 𝟙 _ :=
    (congrArg (consHom · _) (id_tensorHom_id _ _)).trans (consHom_id _ _)
  have e₂ : consHom (𝟙 W₀) (fun j => 𝟙 (W j)) = 𝟙 _ := consHom_id W₀ W
  rw [e₁, e₂] at e
  exact e

end Values

variable (x)

/-- **Values at twisted words give the values at all words.** -/
theorem agreeOnCompactWords_of_twists [D.Full] {K : ℕ → 𝒰} (hK : ∀ n, (tensorLeft (K n)).Full)
    {V₀ : 𝒱} (κ : ∀ n, K (n + 1) ⊗ D.obj V₀ ≅ K n) {p : ℤ → ObjectProperty 𝒰}
    {q : ℤ → ObjectProperty 𝒱} {m : ℤ} (hV₀ : q m V₀)
    (hq : ∀ {a b U W}, q a U → q b W → q (a + b) (U ⊗ W))
    (hp : ∀ {b U}, p b U → ∃ (n : ℕ) (U' : 𝒱), q (b + n * m) U' ∧ Nonempty (K n ⊗ D.obj U' ≅ U))
    {𝒜 : Type*} [Category* 𝒜] {F F' : sheafColours (localSystems X B) ⥤ 𝒜}
    (θ : ∀ {n : ℕ} {a : LabelWord x 𝒱}, (∃ (b : ℤ) (c : Fin a.length → ℤ), q b a.labels.1 ∧
      (∀ j, q (c j) (a.labels.2 j)) ∧ b + ∑ j, c j = n * m) → compactCrystals X _ a.crystal →
        (F.obj (a.twist V D (K n)) ≅ F'.obj (a.twist V D (K n))))
    (hθ : ∀ {n : ℕ} {a b : LabelWord x 𝒱} (i : a ⟶ b) ha hb ha' hb',
      F.map (LabelWord.Hom.twist (K n) i) ≫ (θ (a := b) hb hb').hom =
        (θ (a := a) ha ha').hom ≫ F'.map (LabelWord.Hom.twist (K n) i))
    (hθ' : ∀ {n : ℕ} (a : LabelWord x 𝒱) ha ha' hb hb',
      let s : ((LabelWord.mul V₀).obj a).twist V D (K (n + 1)) ⟶ a.twist V D (K n) :=
        (labelWords x V D a.length).map (Prod.mkHom (Prod.mkHom (K (n + 1) ◁ δ D V₀ a.labels.1 ≫
          (α_ _ _ _).inv ≫ (κ n).hom ▷ D.obj a.labels.1) (𝟙 a.labels.2)) (𝟙 a.crystal))
      F.map s ≫ (θ (a := a) ha ha').hom =
        (θ (a := (LabelWord.mul V₀).obj a) hb hb').hom ≫ F'.map s) :
    AgreeOnCompactWords x V D (pureLabels p q) F F' := by
  let R (N : ℕ) (a : LabelWord x 𝒱) : Prop := (∃ (b : ℤ) (c : Fin a.length → ℤ), q b a.labels.1 ∧
    (∀ j, q (c j) (a.labels.2 j)) ∧ b + ∑ j, c j = N * m) ∧ compactCrystals X _ a.crystal
  have hR {N : ℕ} {a b : LabelWord x 𝒱} (i : a ⟶ b) (ha : R N a) (hb : R N b) :
      F.map (LabelWord.Hom.twist (K N) i) ≫ (θ hb.1 hb.2).hom =
        (θ ha.1 ha.2).hom ≫ F'.map (LabelWord.Hom.twist (K N) i) := hθ i ha.1 hb.1 ha.2 hb.2
  have key (l : ℕ) : ∃ Φ : ∀ {U W}, pureLabels p q l (U, W) → ∀ {C}, compactCrystals X l C →
      (F.obj ((labelWords x V D l).obj ((U, W), C)) ≅
        F'.obj ((labelWords x V D l).obj ((U, W), C))),
      (∀ {U W} (h : pureLabels p q l (U, W)) {N U'} (r : K N ⊗ D.obj U' ≅ U) {C} (hC)
        (h' : R N ⟨l, (U', W), C⟩), Φ h hC = twistedValue (fun h => θ h.1 h.2) r h') ∧
      ∀ {U U₁ W W₁} (h : pureLabels p q l (U, W)) (h₁ : pureLabels p q l (U₁, W₁)) {C C₁}
        (hC : compactCrystals X l C) (hC₁ : compactCrystals X l C₁)
        (f : ((U, W), C) ⟶ ((U₁, W₁), C₁)), F.map ((labelWords x V D l).map f) ≫ (Φ h₁ hC₁).hom =
          (Φ h hC).hom ≫ F'.map ((labelWords x V D l).map f) := by
    obtain ⟨Φ, h, h'⟩ := exists_values_of_twists (labelWords x V D l) hK (D := D) (F := F)
      (F' := F') (R := fun N U' W => ∃ (b : ℤ) (c : Fin l → ℤ), q b U' ∧ (∀ j, q (c j) (W j)) ∧
        b + ∑ j, c j = N * m) (c := compactCrystals X l) (Q := fun U W => pureLabels p q l (U, W))
      (fun {U W} h => by
        obtain ⟨b, a, hb, ha, e⟩ := h
        obtain ⟨n, U', h', r⟩ := hp hb
        exact ⟨n, U', ⟨_, a, h', ha, by linear_combination e⟩, r⟩)
      (fun {n U' W C} h hC => θ (n := n) (a := ⟨l, (U', W), C⟩) h hC)
      (fun {n U' U₁' W W₁ C C₁} u w p h h₁ hC hC₁ => hθ (n := n) (a := ⟨l, (U', W), C⟩)
        (b := ⟨l, (U₁', W₁), C₁⟩) (.map (Prod.mkHom (Prod.mkHom u w) p)) h h₁ hC hC₁)
      (V₀ := fun U' => V₀ ⊗ U') (fun {n U' W} h => by
        obtain ⟨b, a, hb, ha, e⟩ := h
        exact ⟨_, a, hq hV₀ hb, ha, by push_cast; linear_combination e⟩)
      (fun n U' => whiskerLeftIso _ (Functor.Monoidal.μIso D V₀ U').symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (κ n) _)
      (fun {n U' W C} h hC => hθ' (n := n) ⟨l, (U', W), C⟩ h hC _ hC)
    exact ⟨Φ, fun h₁ _ _ r _ hC h₂ => h h₁ h₂.1 r hC, h'⟩
  choose Φ hΦ hΦ' using key
  refine ⟨fun {n L} h {C} hC => Φ n (U := L.1) (W := L.2) h hC,
    fun {n L L'} h h' {C C'} hC hC' f => hΦ' n h h' hC hC' f, ?_, ?_, ?_⟩
  · intro n i s hs U W h h' C P hC hP g
    obtain ⟨b, a, hb, ha, e⟩ := id h
    obtain ⟨N, U', hU', ⟨r⟩⟩ := hp hb
    beta_reduce
    rw [hΦ _ h r hC ⟨⟨_, a, hU', ha, by linear_combination e⟩, hC⟩, hΦ _ h' r hP
      ⟨⟨_, a ∘ exchangeIndex i, hU', fun j => ha _, by
        rw [exchangeIndex_eq_swap]
        exact (congrArg (_ + ·) (Equiv.sum_comp _ a)).trans (by linear_combination e)⟩, hP⟩]
    exact twistedValue_exchange (fun h => θ h.1 h.2) hR i hs r g _ _
  · intro n f h₀ hf U W₀ W h h' C P hC hP g
    obtain ⟨b, a, hb, ha, e⟩ := id h'
    obtain ⟨N, U', hU', ⟨r⟩⟩ := hp hb
    have h₁ : R N ⟨n, (U' ⊗ W₀, W), C⟩ := ⟨⟨_, fun j => a j.succ, hq hU' (ha 0),
      fun j => ha j.succ, by
        rw [Fin.sum_univ_succ] at e
        linear_combination e⟩, hC⟩
    beta_reduce
    rw [hΦ _ h (whiskerLeftIso _ (Functor.Monoidal.μIso D U' W₀).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso r _) hC h₁, hΦ _ h' r hP ⟨⟨_, a, hU', ha, by linear_combination e⟩, hP⟩]
    exact twistedValue_move (fun h => θ h.1 h.2) hR h₀ hf r g _ _
  · intro n f h₀ hf U W₀ W h h' C P hC hP g
    obtain ⟨b, a, hb, ha, e⟩ := id h'
    obtain ⟨N, U', hU', ⟨r⟩⟩ := hp hb
    have h₁ : R N ⟨n + 1, (U', Fin.cons (W₀ ⊗ W 0) fun j => W j.succ), C⟩ :=
      ⟨⟨_, Fin.cons (a 0 + a (Fin.succ 0)) fun j => a j.succ.succ, hU',
        Fin.cases (hq (ha 0) (ha (Fin.succ 0))) fun j => ha j.succ.succ, by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at e
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          linear_combination e⟩, hC⟩
    beta_reduce
    rw [hΦ _ h r hC h₁, hΦ _ h' r hP ⟨⟨_, a, hU', ha, by linear_combination e⟩, hP⟩]
    exact twistedValue_join (fun h => θ h.1 h.2) hR h₀ hf r g _ _

end MainEquivalence

end
