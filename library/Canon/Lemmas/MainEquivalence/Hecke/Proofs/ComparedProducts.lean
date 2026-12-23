import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColoursInTurn
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedTuples
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ProductComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheavesAtLabels

/-!
# Products of comparisons of sheaves with the same labels

Let sheaves with the same labels be compared, as colours.  The comparisons have a product: it
compares the products of the sheaves.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SheafComparison`: comparisons of sheaves with the same labels.
* `SatakeTheory.MainEquivalence.ColourComparison.IsProduct`: the product of two comparisons.
* `SatakeTheory.MainEquivalence.ColourComparison.existsUnique_isProduct`: it exists, and it is unique.
* `SatakeTheory.MainEquivalence.ColourComparison.IsProduct.trans`: products of composites.
-/

universe v₂ u₂ w u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
  MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory

open NewLabels

/-- The first colour of a pair is kept. -/
theorem keepsLetter_keepLabels (Z : NewLabels.{w} 0 × NewLabels.{w} 0) :
    MainEquivalence.KeepsLetter (keepLabels.app Z) (0 : Fin 2) where
  index_eq_some (j : Fin 2) := match j with
    | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
    | 1 => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  bijective _ := Function.bijective_id

/-- The second colour of a pair is kept. -/
theorem keepsLetter_keepFurther (Z : NewLabels.{w} 0 × NewLabels.{w} 0) :
    MainEquivalence.KeepsLetter (keepFurther.app Z) (1 : Fin 2) where
  index_eq_some (j : Fin 2) := match j with
    | 0 => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    | 1 => ⟨fun _ => rfl, fun _ => rfl⟩
  bijective _ := Function.bijective_id

/-- Both colours of a pair go to their product. -/
theorem index_joinMarked {r : ℕ} (Q : NewLabels.{w} (r + 1)) (i : Fin 2) :
    ((joinMarked r).app Q).index i = some (0 : Fin 1) := match i with
  | 0 => rfl
  | 1 => rfl

namespace MainEquivalence.ColourComparison

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ 𝒳₃ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] [Category* 𝒳₃]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {P₃ : 𝒳₃ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {R₃ : ColourReadings hlift hfac P₃}

section Pairs

variable {n m : ℕ} {T₁ U₁ V₁ : 𝒳₁} {T₂ U₂ V₂ : 𝒳₂} {a₁ : T₁ ⟶ U₁} {b₁ : T₁ ⟶ V₁} {a₂ : T₂ ⟶ U₂}
  {b₂ : T₂ ⟶ V₂}
  (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) a₁)
  (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) b₁)
  (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) a₂)
  (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) b₂)
  (c : ColourComparison R₁ R₂ U₁ U₂) (c' : ColourComparison R₁ R₂ V₁ V₂)

/-- Pairs of colours, with comparisons. -/
def pairLetters : ComparedLetters R₁ R₂
    ((besideColour ⋙ LabelledOperator.colours).obj (⟨n, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) T₁ T₂ where
  card (i : Fin 2) := match i with
    | 0 => n
    | 1 => m
  map (i : Fin 2) := match i with
    | 0 => keepLabels.app (⟨n, Fin.elim0⟩, ⟨m, Fin.elim0⟩)
    | 1 => keepFurther.app (⟨n, Fin.elim0⟩, ⟨m, Fin.elim0⟩)
  keepsLetter (i : Fin 2) := match i with
    | 0 => keepsLetter_keepLabels _
    | 1 => keepsLetter_keepFurther _
  left (i : Fin 2) := match i with
    | 0 => U₁
    | 1 => V₁
  right (i : Fin 2) := match i with
    | 0 => U₂
    | 1 => V₂
  toLeft (i : Fin 2) := match i with
    | 0 => a₁
    | 1 => b₁
  toRight (i : Fin 2) := match i with
    | 0 => a₂
    | 1 => b₂
  isStronglyCocartesian_toLeft (i : Fin 2) := match i with
    | 0 => ha₁
    | 1 => hb₁
  isStronglyCocartesian_toRight (i : Fin 2) := match i with
    | 0 => ha₂
    | 1 => hb₂
  comparison (i : Fin 2) := match i with
    | 0 => c
    | 1 => c'

variable (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead)

include hE H₂ ha₁ hb₁ ha₂ hb₂

include H₁ in
/-- **Two comparisons of colours** are one of the pairs. -/
theorem existsUnique_pair :
    ∃! p : ColourComparison R₁ R₂ T₁ T₂, p.Commutes c a₁ a₂ ∧ p.Commutes c' b₁ b₂ := by
  obtain ⟨p, hp, hu⟩ := (pairLetters ha₁ hb₁ ha₂ hb₂ c c').existsUnique hE H₁ H₂
    (@IsHomLift.domain_eq _ _ _ _ P₁ _ _ _ _ _ _ ha₁.toIsHomLift)
    (@IsHomLift.domain_eq _ _ _ _ P₂ _ _ _ _ _ _ ha₂.toIsHomLift)
  exact ⟨p, ⟨hp (0 : Fin 2), hp (1 : Fin 2)⟩, fun p' hp' => hu p' (Fin.forall_fin_two.2 hp')⟩

variable {S₁ : 𝒳₁} {S₂ : 𝒳₂} {r₁ : S₁ ⟶ T₁} {r₂ : S₂ ⟶ T₂} {c c'}

/-- Comparisons commute with arrows to pairs if they do so with both parts. -/
theorem commutes_pair {s : ColourComparison R₁ R₂ S₁ S₂} {p : ColourComparison R₁ R₂ T₁ T₂}
    (hp : p.Commutes c a₁ a₂) (hp' : p.Commutes c' b₁ b₂) (h : s.Commutes c (r₁ ≫ a₁) (r₂ ≫ a₂))
    (h' : s.Commutes c' (r₁ ≫ b₁) (r₂ ≫ b₂)) : s.Commutes p r₁ r₂ :=
  (pairLetters ha₁ hb₁ ha₂ hb₂ c c').commutes hE H₂
    (@IsHomLift.domain_eq _ _ _ _ P₁ _ _ _ _ _ _ ha₁.toIsHomLift)
      (Fin.forall_fin_two.2 ⟨hp, hp'⟩) (Fin.forall_fin_two.2 ⟨h, h'⟩)

end Pairs

variable {X : Over (Spec (CommRingCat.of k))} {W₁ W₂ W₃ : Prestack k} {𝒜 : Prestack k → Type u₂}
  [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
  {F : TensorPullback 𝒜}

variable (R₁ R₂) in
/-- Comparisons of two sheaves with the same labels, as colours. -/
abbrev _root_.SatakeTheory.MainEquivalence.SheafComparison
    (K₁ : SheafColours P₁ F (labelledSpreads X W₁) (firstLabels X W₁) (secondLabels X W₁))
    (K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)) {n : ℕ}
    (A₁ : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩)))
    (A₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩))) :=
  ColourComparison R₁ R₂ ((K₁.colour ⟨n, Fin.elim0⟩).obj A₁) ((K₂.colour ⟨n, Fin.elim0⟩).obj A₂)

variable {K₁ : SheafColours P₁ F (labelledSpreads X W₁) (firstLabels X W₁) (secondLabels X W₁)}
  {K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)}
  {K₃ : SheafColours P₃ F (labelledSpreads X W₃) (firstLabels X W₃) (secondLabels X W₃)} {n : ℕ}
  {A₁ B₁ E₁ G₁ : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩))}
  {A₂ B₂ E₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩))}
  {A₃ B₃ : 𝒜 ((labelledSpreads X W₃).obj (op ⟨n, Fin.elim0⟩))}

/-- `d` is **the product of the comparisons** `c` and `c'` of sheaves with the same labels. -/
def IsProduct (c : SheafComparison R₁ R₂ K₁ K₂ A₁ A₂) (c' : SheafComparison R₁ R₂ K₁ K₂ B₁ B₂)
    (d : SheafComparison R₁ R₂ K₁ K₂ (A₁ ⊗ B₁) (A₂ ⊗ B₂)) : Prop :=
  ∀ {T₁ a₁ b₁}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₁)
    {T₂ a₂ b₂} (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₂)
    {p : ColourComparison R₁ R₂ T₁ T₂}, p.Commutes c a₁ a₂ → p.Commutes c' b₁ b₂ →
      p.Commutes d (K₁.inTurn ha₁ hb₁) (K₂.inTurn ha₂ hb₂)

variable {c : SheafComparison R₁ R₂ K₁ K₂ A₁ A₂} {c' : SheafComparison R₁ R₂ K₁ K₂ B₁ B₂}
  {d : SheafComparison R₁ R₂ K₁ K₂ (A₁ ⊗ B₁) (A₂ ⊗ B₂)}

variable (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP₁ : SplitsColours P₁) (hP₂ : SplitsColours P₂)

omit [CharZero k] in
/-- The product does not depend on the pair. -/
private theorem inTurn_eq {T₁' a₁' b₁' T₁ a₁ b₁}
    (ha₁' : P₁.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₁')
    (hb₁' : P₁.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₁')
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₁)
    {φ : T₁' ⟶ T₁} (h : φ ≫ a₁ = a₁') (h' : φ ≫ b₁ = b₁') :
    φ ≫ K₁.inTurn (A := A₁) (B := B₁) ha₁ hb₁ = K₁.inTurn ha₁' hb₁' := by
  have e := K₁.inTurn_naturality ha₁' hb₁' ha₁ hb₁ (f := 𝟙 A₁) (g := 𝟙 B₁) (t := φ)
    ((congrArg (_ ≫ ·) ((K₁.colour _).map_id _)).trans ((Category.comp_id _).trans h.symm))
    ((congrArg (_ ≫ ·) ((K₁.colour _).map_id _)).trans ((Category.comp_id _).trans h'.symm))
  rw [← e, id_tensorHom_id]
  exact (congrArg (_ ≫ ·) ((K₁.colour _).map_id _)).trans (Category.comp_id _)

include hE H₂ hP₁ hP₂ in
/-- The product may be tested on one pair of colours. -/
theorem isProduct_of_commutes {T₁ a₁ b₁}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₁)
    {T₂ a₂ b₂} (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₂)
    {p : ColourComparison R₁ R₂ T₁ T₂} (hp : p.Commutes c a₁ a₂) (hp' : p.Commutes c' b₁ b₂)
    (hd : p.Commutes d (K₁.inTurn ha₁ hb₁) (K₂.inTurn ha₂ hb₂)) : IsProduct c c' d := by
  intro T₁' a₁' b₁' ha₁' hb₁' T₂' a₂' b₂' ha₂' hb₂' p' hc hc'
  obtain ⟨φ₁, h₁, e₁, e₁'⟩ := hP₁.exists_iso ha₁' hb₁' ha₁ hb₁
  obtain ⟨φ₂, h₂, e₂, e₂'⟩ := hP₂.exists_iso ha₂' hb₂' ha₂ hb₂
  have h : p'.Commutes p φ₁.hom φ₂.hom := commutes_pair ha₁ hb₁ ha₂ hb₂ hE H₂ hp hp'
    (by rwa [e₁, e₂]) (by rwa [e₁', e₂'])
  rw [← inTurn_eq ha₁' hb₁' ha₁ hb₁ e₁ e₁', ← inTurn_eq ha₂' hb₂' ha₂ hb₂ e₂ e₂']
  exact fun {_ _} => h.comp hd h₁ h₂ (K₁.isStronglyCocartesian_inTurn ha₁ hb₁).toIsHomLift
    (K₂.isStronglyCocartesian_inTurn ha₂ hb₂).toIsHomLift fun i =>
      (congrArg Option.isSome (index_joinMarked (allMarked n) i)).trans rfl

include hE H₁ H₂ hP₁ hP₂ in
/-- **Two comparisons have a product**, and only one. -/
theorem existsUnique_isProduct (hP : R₁.HasProducts)
    (c : ColourComparison R₁ R₂ ((K₁.colour ⟨n, Fin.elim0⟩).obj A₁)
      ((K₂.colour ⟨n, Fin.elim0⟩).obj A₂))
    (c' : ColourComparison R₁ R₂ ((K₁.colour ⟨n, Fin.elim0⟩).obj B₁)
      ((K₂.colour ⟨n, Fin.elim0⟩).obj B₂)) : ∃! d, IsProduct c c' d := by
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := hP₁.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K₁.obj_colour A₁) (K₁.obj_colour B₁)
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := hP₂.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K₂.obj_colour A₂) (K₂.obj_colour B₂)
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ c c' hE H₁ H₂
  obtain ⟨d, hd, hu⟩ := existsUnique_product hE H₁ H₂ hP (index_joinMarked (allMarked n)) p
    (K₁.isStronglyCocartesian_inTurn ha₁ hb₁) (K₂.isStronglyCocartesian_inTurn ha₂ hb₂).toIsHomLift
  exact ⟨d, isProduct_of_commutes hE H₂ hP₁ hP₂ ha₁ hb₁ ha₂ hb₂ hp hp' hd, fun d' hd' =>
    hu d' (hd' ha₁ hb₁ ha₂ hb₂ hp hp')⟩

variable (K₁) in
omit [CharZero k] in
include hP₁ in
/-- Two sheaves are the parts of a pair. -/
private theorem exists_parts (A B : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩))) :
    ∃ (T : 𝒳₁) (a : T ⟶ (K₁.colour ⟨n, Fin.elim0⟩).obj A)
      (b : T ⟶ (K₁.colour ⟨n, Fin.elim0⟩).obj B),
      P₁.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a ∧
        P₁.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b :=
  hP₁.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) (K₁.obj_colour A) (K₁.obj_colour B)

include hE H₁ H₂ hP₁ hP₂ in
/-- **Products of composites** are the composites of the products. -/
theorem IsProduct.trans (H₃ : R₃.IsRead) (hP₃ : SplitsColours P₃)
    {c₂ : SheafComparison R₂ R₃ K₂ K₃ A₂ A₃} {c₂' : SheafComparison R₂ R₃ K₂ K₃ B₂ B₃}
    {d₂ : SheafComparison R₂ R₃ K₂ K₃ (A₂ ⊗ B₂) (A₃ ⊗ B₃)} (h : IsProduct c c' d)
    (h₂ : IsProduct c₂ c₂' d₂) : IsProduct (c.trans c₂) (c'.trans c₂') (d.trans d₂) := by
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := exists_parts K₁ hP₁ A₁ B₁
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := exists_parts K₂ hP₂ A₂ B₂
  obtain ⟨T₃, a₃, b₃, ha₃, hb₃⟩ := exists_parts K₃ hP₃ A₃ B₃
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ c c' hE H₁ H₂
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := existsUnique_pair ha₂ hb₂ ha₃ hb₃ c₂ c₂' hE H₂ H₃
  exact isProduct_of_commutes hE H₃ hP₁ hP₃ ha₁ hb₁ ha₃ hb₃ (p := p.trans r)
    (fun {_ _} => hp.trans hr ha₁.toIsHomLift ha₂.toIsHomLift)
    (fun {_ _} => hp'.trans hr' hb₁.toIsHomLift hb₂.toIsHomLift)
    fun {_ _} => Commutes.trans (fun {_ _} => h ha₁ hb₁ ha₂ hb₂ hp hp')
      (fun {_ _} => h₂ ha₂ hb₂ ha₃ hb₃ hr hr') (K₁.isStronglyCocartesian_inTurn ha₁ hb₁).toIsHomLift
        (K₂.isStronglyCocartesian_inTurn ha₂ hb₂).toIsHomLift

variable (K₁) in
/-- Maps of sheaves as comparisons. -/
abbrev ofMap (f : A₁ ⟶ E₁) : SheafComparison R₁ R₁ K₁ K₁ A₁ E₁ :=
  ofHom ((K₁.colour ⟨n, Fin.elim0⟩).map f) (K₁.isHomLift_map f)

include hE H₁ hP₁ in
/-- **Products of maps of sheaves** are maps of the products. -/
theorem isProduct_ofMap (f : A₁ ⟶ E₁) (g : B₁ ⟶ G₁) :
    IsProduct (R₁ := R₁) (ofMap K₁ f) (ofMap K₁ g) (ofMap K₁ (f ⊗ₘ g)) := by
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := exists_parts K₁ hP₁ A₁ B₁
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := exists_parts K₁ hP₁ E₁ G₁
  obtain ⟨t, ⟨ht, h, h'⟩, -⟩ := hP₁.existsUnique ha₂ hb₂ (𝟙 _)
    ((Category.id_comp (keepLabels.app _)).symm ▸
      ha₁.toIsHomLift.comp_right_id (K₁.isHomLift_map f))
    ((Category.id_comp (keepFurther.app _)).symm ▸
      hb₁.toIsHomLift.comp_right_id (K₁.isHomLift_map g))
  exact isProduct_of_commutes hE H₁ hP₁ hP₁ ha₁ hb₁ ha₂ hb₂ (p := ofHom t ht)
    (fun {_ _} => commutes_ofHom h.symm) (fun {_ _} => commutes_ofHom h'.symm)
    fun {_ _} => commutes_ofHom (K₁.inTurn_naturality ha₁ hb₁ ha₂ hb₂ h.symm h'.symm)

end MainEquivalence.ColourComparison

end SatakeTheory

end
