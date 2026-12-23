import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Shuffle

/-!
# Normal forms related by regauging

Two normal forms are related by an invertible 2-cell when it shuffles their circles and absorbs a
word of exchanges of their pairs, up to a move of their words. The relation is reflexive and
transitive, and is preserved by appended exchanges and by inserted pairs.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} (obj : O → M) {a b : O} (e : tensorObj (obj a) (obj b) ⟶ unit)
  (c : unit ⟶ tensorObj (obj a) (obj b)) {L L' : List O}

/-- Pairs followed by a word absorb an exchange of the pairs moved into the word. -/
def gaugeIso {P P' : List Unit} (g : SwapWord P P') {w : SwapWord (pairList a b P) L}
    {w' : SwapWord (pairList a b P') L} (m : SwapMove (.comp (g.double a b) w') w) :
    pairsHom obj c P ≫ w.eval obj ≅ pairsHom obj c P' ≫ w'.eval obj :=
  whiskerLeftIso _ (m.eval obj).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (pairsGauge obj c g) (w'.eval obj)

/-- A common 1-morphism in front may be pulled out of a conjugation. -/
theorem prefix_trans {B : Type u} [Bicategory.{w, v} B] {w₀ x l z : B} {E E' : w₀ ⟶ x}
    {A A' : x ⟶ l} {v : l ⟶ z} {K K' : x ⟶ z} (σ : E ≅ E') (k : A ≫ v ≅ K) (k' : A' ≫ v ≅ K')
    (θ : A ≅ A') :
    (α_ E A v ≪≫ whiskerLeftIso E k).symm ≪≫
        whiskerRightIso (whiskerRightIso σ A ≪≫ whiskerLeftIso E' θ) v ≪≫
        (α_ E' A' v ≪≫ whiskerLeftIso E' k') =
      whiskerRightIso σ K ≪≫ whiskerLeftIso E' (k.symm ≪≫ whiskerRightIso θ v ≪≫ k') := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = E ◁ k.inv ⊗≫ σ.hom ▷ (A ≫ v) ⊗≫ E' ◁ θ.hom ▷ v ⊗≫ E' ◁ k'.hom := by bicategory
    _ = (E ◁ k.inv ≫ σ.hom ▷ (A ≫ v)) ⊗≫ E' ◁ θ.hom ▷ v ⊗≫ E' ◁ k'.hom := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- An absorption is carried through two stacked squares. -/
theorem absorb_comp {B : Type u} [Bicategory.{w, v} B] {x y₁ y₂ y₃ z₁ z₂ z₃ : B} {P₁ : x ⟶ y₁}
    {P₂ : x ⟶ y₂} {u₁ : y₁ ⟶ z₁} {u₂ : y₂ ⟶ z₂} {v : y₃ ⟶ z₃} {f : y₁ ⟶ y₂} {f' : y₂ ⟶ y₃}
    {h : y₁ ⟶ y₃} {F : z₁ ⟶ z₂} {F' : z₂ ⟶ z₃} {H H' : z₁ ⟶ z₃} (r : BicatSquare u₁ v h H)
    (s : BicatSquare u₁ u₂ f F) (t : BicatSquare u₂ v f' F') (q : F ≫ F' ≅ H')
    (m : f ≫ f' ≅ h) (k : H' ≅ H) (p : P₁ ≫ f ≅ P₂) (θ : P₁ ≫ h ≅ P₂ ≫ f' :=
      whiskerLeftIso P₁ m.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso p f')
    (hk : BicatSquare.IsNatural (BicatSquare.changeSides (Iso.refl _) q (s.comp t)) r m.hom
      k.hom)
    (hθ : θ = whiskerLeftIso P₁ m.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso p f' := by rfl) :
    (α_ P₁ h v ≪≫ whiskerLeftIso P₁ r ≪≫ (α_ _ _ _).symm).symm ≪≫ whiskerRightIso θ v ≪≫
        (α_ P₂ f' v ≪≫ whiskerLeftIso P₂ t ≪≫ (α_ _ _ _).symm) =
      whiskerLeftIso (P₁ ≫ u₁) (q ≪≫ k).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso P₁ s.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso p u₂) F' := by
  subst hθ
  ext
  simp only [BicatSquare.IsNatural] at hk
  have e : r.inv = u₁ ◁ k.inv ≫ (BicatSquare.changeSides (Iso.refl _) q (s.comp t)).inv ≫
      m.hom ▷ v := by
    rw [← cancel_epi r.hom, Iso.hom_inv_id]
    rw [← cancel_epi (m.hom ▷ v), reassoc_of% hk]
    simp
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [e]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ P₁ ◁ u₁ ◁ (k.inv ≫ q.inv) ⊗≫ P₁ ◁ s.inv ▷ F' ⊗≫
          P₁ ◁ f ◁ t.inv ⊗≫ P₁ ◁ (m.hom ≫ m.inv) ▷ v ⊗≫ p.hom ▷ (f' ≫ v) ⊗≫ P₂ ◁ t.hom ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P₁ ◁ u₁ ◁ (k.inv ≫ q.inv) ⊗≫ P₁ ◁ s.inv ▷ F' ⊗≫
          (P₁ ≫ f) ◁ t.inv ⊗≫ (p.hom ▷ (f' ≫ v) ≫ P₂ ◁ t.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ P₁ ◁ u₁ ◁ (k.inv ≫ q.inv) ⊗≫ P₁ ◁ s.inv ▷ F' ⊗≫
          (P₁ ≫ f) ◁ (t.inv ≫ t.hom) ⊗≫ p.hom ▷ (u₂ ≫ F') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Tensoring twice on the left respects composition in two steps. -/
theorem compTensorLeft_eq (x y : M) {p q r : M} (f : p ⟶ q) (g : q ⟶ r) :
    compTensorLeft x (tensorHom (𝟙 y) f) (tensorHom (𝟙 y) g) ≪≫
        tensorIso (Iso.refl _) (compTensorLeft y f g) =
      tensorComp (𝟙 x) (tensorHom (𝟙 y) f) (𝟙 x) (tensorHom (𝟙 y) g) ≪≫
        tensorIso (λ_ (𝟙 x)) (compTensorLeft y f g) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  erw [← HomFunctor.tensorHom₂_comp]
  simp

/-- The circle of an inserted and removed pair is natural in what precedes it. -/
theorem headCircle_natural {x y z : M} (e : tensorObj x y ⟶ unit) (c : unit ⟶ tensorObj x y)
    {u u' : unit ⟶ z} (η : u ⟶ u') :
    η ▷ (coevHead c z ≫ evHead e z) ≫ (headCircle e c u').hom =
      (headCircle e c u).hom ≫ (c ≫ e) ◁ η := by
  have h₁ := coevHeadNat_natural c η
  have h₂ := evHeadNat_natural e η
  simp only [BicatSquare.IsNatural] at h₁ h₂
  simp only [headCircle, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, h₂, Bicategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

/-- Insertion followed by removal, conjugated into a further factor behind a common
1-morphism. -/
theorem close_trans {B : Type u} [Bicategory.{w, v} B] {o x y : B} {E E' : o ⟶ o}
    {A A' : o ⟶ x} {q : x ⟶ y} {ev : y ⟶ x} {K : o ⟶ o} {X X' : o ⟶ y} (σ : E ≅ E')
    (θ : A ≅ A') (k : (E ≫ A) ≫ q ≅ X) (k' : (E' ≫ A') ≫ q ≅ X') (s : A ≫ q ≫ ev ≅ K ≫ A)
    (s' : A' ≫ q ≫ ev ≅ K ≫ A') (hs : θ.hom ▷ (q ≫ ev) ≫ s'.hom = s.hom ≫ K ◁ θ.hom) :
    (whiskerRightIso k.symm ev ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso E s ≪≫
          (α_ _ _ _).symm).symm ≪≫
        whiskerRightIso (k.symm ≪≫
          whiskerRightIso (whiskerRightIso σ A ≪≫ whiskerLeftIso E' θ) q ≪≫ k') ev ≪≫
        (whiskerRightIso k'.symm ev ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso E' s' ≪≫
          (α_ _ _ _).symm) =
      whiskerRightIso (whiskerRightIso σ K) A ≪≫ whiskerLeftIso (E' ≫ K) θ := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ E ◁ s.inv ⊗≫ (k.hom ≫ k.inv) ▷ ev ⊗≫ σ.hom ▷ (A ≫ q ≫ ev) ⊗≫
          E' ◁ θ.hom ▷ (q ≫ ev) ⊗≫ (k'.hom ≫ k'.inv) ▷ ev ⊗≫ E' ◁ s'.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (E ◁ s.inv ≫ σ.hom ▷ (A ≫ q ≫ ev)) ⊗≫
          E' ◁ (θ.hom ▷ (q ≫ ev) ≫ s'.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ σ.hom ▷ (K ≫ A) ⊗≫ E' ◁ (s.inv ≫ s.hom) ⊗≫ E' ◁ K ◁ θ.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hs]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Regaugings compose. -/
theorem gaugeIso_comp {P P' P'' : List Unit} {g : SwapWord P P'} {g' : SwapWord P' P''}
    {w : SwapWord (pairList a b P) L} {w' : SwapWord (pairList a b P') L}
    {w'' : SwapWord (pairList a b P'') L} (m : SwapMove (.comp (g.double a b) w') w)
    (m' : SwapMove (.comp (g'.double a b) w'') w') :
    gaugeIso obj c g m ≪≫ gaugeIso obj c g' m' =
      gaugeIso obj c (.comp g g')
        (.trans (.assoc _ _ _) (.trans (.whiskerLeft _ m') m)) := by
  ext
  simp only [gaugeIso, SwapMove.eval, pairsGauge, Iso.trans_hom, Iso.symm_hom, Iso.trans_symm,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  dsimp [whiskerLeftIso]
  rw [← whisker_exchange_assoc]
  simp

/-- Keeping the pairs is the identity regauging. -/
theorem gaugeIso_id {P : List Unit} (w : SwapWord (pairList a b P) L) :
    gaugeIso obj c (.id P) (.leftUnit w) = Iso.refl _ := by
  ext
  simp [gaugeIso, SwapMove.eval, pairsGauge]

namespace PairNormal

/-- Two normal forms differ by a shuffle of circles and a regauging of pairs. -/
inductive Related : ∀ N N' : PairNormal a b L, (N.eval obj e c ≅ N'.eval obj e c) → Prop
  /-- A shuffle and a regauging. -/
  | mk {n : ℕ} {P P' : List Unit} {w : SwapWord (pairList a b P) L}
      {w' : SwapWord (pairList a b P') L} {σ : endoPow (c ≫ e) n ≅ endoPow (c ≫ e) n}
      (hσ : IsShuffle (c ≫ e) σ) (g : SwapWord P P')
      (m : SwapMove (.comp (g.double a b) w') w) :
      Related ⟨n, P, w⟩ ⟨n, P', w'⟩
        (whiskerRightIso σ _ ≪≫ whiskerLeftIso _ (gaugeIso obj c g m))

variable {obj e c}

/-- The number of circles of related normal forms is the same. -/
theorem Related.loops_eq {N N' : PairNormal a b L} {θ : N.eval obj e c ≅ N'.eval obj e c}
    (h : Related obj e c N N' θ) : N.loops = N'.loops := by
  obtain ⟨hσ, g, m⟩ := h
  rfl

/-- A normal form is related to itself. -/
theorem Related.refl (N : PairNormal a b L) : Related obj e c N N (Iso.refl _) := by
  obtain ⟨n, P, w⟩ := N
  have h : Iso.refl (eval obj e c ⟨n, P, w⟩) =
      whiskerRightIso (Iso.refl (endoPow (c ≫ e) n)) _ ≪≫
        whiskerLeftIso _ (gaugeIso obj c (.id P) (.leftUnit w)) := by
    ext
    simp [gaugeIso, SwapMove.eval, pairsGauge]
  rw [h]
  exact .mk (.refl n) _ _

/-- Related normal forms compose. -/
theorem Related.trans {N N' N'' : PairNormal a b L} {θ : N.eval obj e c ≅ N'.eval obj e c}
    {θ' : N'.eval obj e c ≅ N''.eval obj e c} (h : Related obj e c N N' θ)
    (h' : Related obj e c N' N'' θ') : Related obj e c N N'' (θ ≪≫ θ') := by
  obtain @⟨n, P, P', w, w', σ, hσ, g, m⟩ := h
  cases h' with
  | @mk _ _ P'' _ w'' σ' hσ' g' m' =>
    have h₀ : (whiskerRightIso σ _ ≪≫ whiskerLeftIso _ (gaugeIso obj c g m)) ≪≫
          (whiskerRightIso σ' _ ≪≫ whiskerLeftIso _ (gaugeIso obj c g' m')) =
        whiskerRightIso (σ ≪≫ σ') _ ≪≫
          whiskerLeftIso _ (gaugeIso obj c (.comp g g')
            (.trans (.assoc _ _ _) (.trans (.whiskerLeft _ m') m))) := by
      ext
      simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
        Category.assoc]
      rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp]
      exact congrArg (fun η => _ ≫ _ ≫ _ ◁ η) (congrArg Iso.hom (gaugeIso_comp obj c m m'))
    rw [h₀]
    exact .mk (hσ.trans hσ') _ _

/-- Appended exchanges preserve relatedness. -/
theorem Related.appendWord {N N' : PairNormal a b L} {θ : N.eval obj e c ≅ N'.eval obj e c}
    (h : Related obj e c N N' θ) (u : SwapWord L L') :
    Related obj e c (N.appendWord u) (N'.appendWord u)
      ((N.evalAppendWord obj e c u).symm ≪≫ whiskerRightIso θ _ ≪≫
        N'.evalAppendWord obj e c u) := by
  obtain @⟨n, P, P', w, w', σ, hσ, g, m⟩ := h
  have h₀ : (evalAppendWord obj e c (⟨n, P, w⟩ : PairNormal a b L) u).symm ≪≫
        whiskerRightIso (whiskerRightIso σ _ ≪≫ whiskerLeftIso _ (gaugeIso obj c g m)) _ ≪≫
        evalAppendWord obj e c ⟨n, P', w'⟩ u =
      whiskerRightIso σ _ ≪≫
        whiskerLeftIso _ (gaugeIso obj c g
          (.trans (.symm (.assoc _ _ u)) (.whiskerRight m u))) := by
    ext
    simp only [gaugeIso, evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  rw [h₀]
  exact .mk hσ _ _

/-- The word moved under an inserted pair. -/
@[reducible]
def liftGaugeMove {P P' : List Unit} {g : SwapWord P P'} {w : SwapWord (pairList a b P) L}
    {w' : SwapWord (pairList a b P') L} (m : SwapMove (.comp (g.double a b) w') w) :
    SwapMove (.comp ((SwapWord.lift () g).double a b) (.lift a (.lift b w')))
      (.lift a (.lift b w)) :=
  .trans (.trans (.liftComp a _ _) (.lift a (.liftComp b _ _))) (.lift a (.lift b m))

/-- An inserted pair carries a regauging to the regauging of the other pairs. -/
theorem addPair_gauge {n : ℕ} {P P' : List Unit} {w : SwapWord (pairList a b P) L}
    {w' : SwapWord (pairList a b P') L} (σ : endoPow (c ≫ e) n ≅ endoPow (c ≫ e) n)
    (g : SwapWord P P') (m : SwapMove (.comp (g.double a b) w') w) :
    (evalAddPair obj e c (⟨n, P, w⟩ : PairNormal a b L)).symm ≪≫
        whiskerRightIso (whiskerRightIso σ _ ≪≫ whiskerLeftIso _ (gaugeIso obj c g m)) _ ≪≫
        evalAddPair obj e c ⟨n, P', w'⟩ =
      whiskerRightIso σ _ ≪≫
        whiskerLeftIso _ (gaugeIso obj c (.lift () g) (liftGaugeMove m)) := by
  have hn := coevHeadNat_natural c (m.eval obj).hom
  rw [coevHeadNat_comp c ((g.double a b).eval obj) (w'.eval obj)] at hn
  refine (prefix_trans σ _ _ _).trans ?_
  refine congrArg (fun θ => whiskerRightIso σ _ ≪≫ whiskerLeftIso _ θ) ?_
  refine (absorb_comp _ _ _ _ _ (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (m.eval obj)))
    (pairsGauge obj c g) _ hn).trans ?_
  simp only [gaugeIso, SwapMove.eval, pairsGauge]
  refine congrArg (fun θ => whiskerLeftIso _ (Iso.symm θ) ≪≫ _) ?_
  rw [← compTensorLeft_eq]

/-- Inserted pairs preserve relatedness. -/
theorem Related.addPair {N N' : PairNormal a b L} {θ : N.eval obj e c ≅ N'.eval obj e c}
    (h : Related obj e c N N' θ) :
    Related obj e c N.addPair N'.addPair
      ((N.evalAddPair obj e c).symm ≪≫ whiskerRightIso θ _ ≪≫ N'.evalAddPair obj e c) := by
  obtain @⟨n, P, P', w, w', σ, hσ, g, m⟩ := h
  rw [addPair_gauge σ g m]
  exact .mk hσ _ _

/-- The circle left by a pair inserted and removed preserves relatedness. -/
theorem Related.closePair {N N' : PairNormal a b L} {θ : N.eval obj e c ≅ N'.eval obj e c}
    (h : Related obj e c N N' θ) :
    Related obj e c N.addLoop N'.addLoop
      ((N.evalClosePair obj e c).symm ≪≫
        whiskerRightIso
          ((N.evalAddPair obj e c).symm ≪≫ whiskerRightIso θ _ ≪≫ N'.evalAddPair obj e c) _ ≪≫
        N'.evalClosePair obj e c) := by
  obtain @⟨n, P, P', w, w', σ, hσ, g, m⟩ := h
  have h₀ : (evalClosePair obj e c (⟨n, P, w⟩ : PairNormal a b L)).symm ≪≫
        whiskerRightIso ((evalAddPair obj e c (⟨n, P, w⟩ : PairNormal a b L)).symm ≪≫
          whiskerRightIso (whiskerRightIso σ _ ≪≫ whiskerLeftIso _ (gaugeIso obj c g m)) _ ≪≫
          evalAddPair obj e c ⟨n, P', w'⟩) _ ≪≫
        evalClosePair obj e c ⟨n, P', w'⟩ =
      whiskerRightIso (whiskerRightIso σ (c ≫ e)) _ ≪≫
        whiskerLeftIso _ (gaugeIso obj c g m) := by
    simp only [evalClosePair]
    exact close_trans σ _ _ _ _ _ (headCircle_natural e c (gaugeIso obj c g m).hom)
  rw [h₀]
  exact .mk hσ.succ g m

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
