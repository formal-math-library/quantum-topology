import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AssociativeColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FollowedComparisons
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples

/-!
# Products of comparisons are associative

Let sheaves with the same labels be compared, as colours.  The comparisons have products, and these
are associative, as the products of three sheaves are.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsTurn`: the product of two sheaves that belong to some of several
  colours with the same labels.
* `SatakeTheory.MainEquivalence.ColourComparison.IsProduct.assoc`
-/

universe v₂ u₂ w u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne LanglandsStatement LanglandsStatement.HeckeActionOperad MonoidalCategory
  Opposite SatakeTheory.CoarseFunctor
open LanglandsTheory (IsNodeBijective)

noncomputable section

namespace SatakeTheory

open NewLabels

namespace MainEquivalence

section Colours

variable {n m : ℕ}

/-- One of several colours with the same labels is kept. -/
theorem keepsLetter_positionMap (i : Fin m) : KeepsLetter
    (positionMap (sameColours.{w} n m) i : sameColours n m ⟶ (heckeObject n).points) i where
  index_eq_some _ := ⟨eq_of_positionIndex, fun h => h ▸ positionIndex_self _ _⟩
  bijective _ := Function.bijective_id

/-- Keeping one colour is a join. -/
theorem positionMap_sameColours (i : Fin m) :
    (positionMap (sameColours.{w} n m) i : sameColours n m ⟶ sameColours n 1) =
      joinColours n (positionIndex i) fun j => ⟨i, positionIndex_self i j⟩ :=
  factorisation_hom_ext rfl (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ h => h.elim

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} (hP : SplitsColours P)
  {S T U V : 𝒳} {a : T ⟶ U} {b : T ⟶ V}
  (ha : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a)
  (hb : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b)
  {ψ : Fin m → Option (Fin 2)} {hψ : ∀ j, ∃ i, ψ i = some j}
  (ho : ∀ i i' j j', ψ i = some j → ψ i' = some j' → j < j' → i < i')

include ho in
/-- Joins to a pair, at the first colour. -/
theorem joinColours_comp_keepLabels {φ : Fin m → Option (Fin 1)} {hφ}
    (h : ∀ i, (ψ i).bind ![some (0 : Fin 1), none] = φ i) : (joinColours.{w} n ψ hψ ≫ toPair n) ≫
      keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) = joinColours n φ hφ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) toPair_comp_keepFirst).trans
    (joinColours_comp n h ho))

include ho in
/-- Joins to a pair, at the second colour. -/
theorem joinColours_comp_keepFurther {φ : Fin m → Option (Fin 1)} {hφ}
    (h : ∀ i, (ψ i).bind ![none, some (0 : Fin 1)] = φ i) : (joinColours.{w} n ψ hψ ≫ toPair n) ≫
      keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) = joinColours n φ hφ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) toPair_comp_keepSecond).trans
    (joinColours_comp n h ho))

include ho in
/-- Joins to a pair, and then to one colour. -/
theorem joinColours_comp_joinMarked {φ : Fin m → Option (Fin 1)} {hφ}
    (h : ∀ i, (ψ i).bind ![some (0 : Fin 1), some 0] = φ i) :
    (joinColours.{w} n ψ hψ ≫ toPair n) ≫ (joinMarked n).app (allMarked n) = joinColours n φ hφ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) toPair_comp_joinMarked).trans
    (joinColours_comp n h ho))

include hP ha hb in
/-- Arrows to a pair are universal if both parts are. -/
theorem isStronglyCocartesian_of_pair (hI : HasImages P) {C : FactorisationOperad.{w}}
    {g : C ⟶ (besideColour ⋙ LabelledOperator.colours).obj (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)}
    {r : S ⟶ T} (hr : P.IsHomLift g r)
    (h : P.IsStronglyCocartesian (g ≫ keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) (r ≫ a))
    (h' : P.IsStronglyCocartesian (g ≫ keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) (r ≫ b)) :
    P.IsStronglyCocartesian g r := by
  obtain ⟨T', φ, hφ⟩ := hI g S (IsHomLift.domain_eq P g r)
  obtain ⟨i, hi, rfl⟩ := exists_fac hφ hr (Category.comp_id g).symm
  have h₁ := isStronglyCocartesian_of_fac hφ (ha.toIsHomLift.comp_left_id hi)
    (by rwa [← Category.assoc]) rfl
  have h₂ := isStronglyCocartesian_of_fac hφ (hb.toIsHomLift.comp_left_id hi)
    (by rwa [← Category.assoc]) rfl
  obtain ⟨j, hj, e₁, e₂⟩ := hP.exists_iso h₁ h₂ ha hb
  have e : i = j.hom := (hP.existsUnique ha hb (𝟙 _) ((Category.id_comp (keepLabels.app _)).symm ▸
    h₁.toIsHomLift) ((Category.id_comp (keepFurther.app _)).symm ▸ h₂.toIsHomLift)).unique
      ⟨hi, rfl, rfl⟩ ⟨hj, e₁, e₂⟩
  have := Functor.IsStronglyCocartesian.of_isIso P (𝟙 ((besideColour ⋙ LabelledOperator.colours).obj
    ((⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) : NewLabels.{w} 0 × NewLabels.{w} 0))) j.hom
  exact e ▸ hφ.comp_right_id this

end Colours

section Triples

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂} {n : ℕ}

/-- Three colours with the same labels, with comparisons. -/
def tripleLetters {T₁ U₁ V₁ W₁ : 𝒳₁} {T₂ U₂ V₂ W₂ : 𝒳₂} {x₁ : T₁ ⟶ U₁} {y₁ : T₁ ⟶ V₁} {z₁ : T₁ ⟶ W₁}
    {x₂ : T₂ ⟶ U₂} {y₂ : T₂ ⟶ V₂} {z₂ : T₂ ⟶ W₂}
    (hx₁ : P₁.IsStronglyCocartesian (positionMap (sameColours n 3) (0 : Fin 3)) x₁)
    (hy₁ : P₁.IsStronglyCocartesian (positionMap (sameColours n 3) (1 : Fin 3)) y₁)
    (hz₁ : P₁.IsStronglyCocartesian (positionMap (sameColours n 3) (2 : Fin 3)) z₁)
    (hx₂ : P₂.IsStronglyCocartesian (positionMap (sameColours n 3) (0 : Fin 3)) x₂)
    (hy₂ : P₂.IsStronglyCocartesian (positionMap (sameColours n 3) (1 : Fin 3)) y₂)
    (hz₂ : P₂.IsStronglyCocartesian (positionMap (sameColours n 3) (2 : Fin 3)) z₂)
    (c : ColourComparison R₁ R₂ U₁ U₂) (c' : ColourComparison R₁ R₂ V₁ V₂)
    (c'' : ColourComparison R₁ R₂ W₁ W₂) : ComparedLetters R₁ R₂ (sameColours n 3) T₁ T₂ where
  card _ := n
  map i := positionMap _ i
  keepsLetter i := keepsLetter_positionMap i
  left (i : Fin 3) := match i with
    | 0 => U₁
    | 1 => V₁
    | 2 => W₁
  right (i : Fin 3) := match i with
    | 0 => U₂
    | 1 => V₂
    | 2 => W₂
  toLeft (i : Fin 3) := match i with
    | 0 => x₁
    | 1 => y₁
    | 2 => z₁
  toRight (i : Fin 3) := match i with
    | 0 => x₂
    | 1 => y₂
    | 2 => z₂
  isStronglyCocartesian_toLeft (i : Fin 3) := match i with
    | 0 => hx₁
    | 1 => hy₁
    | 2 => hz₁
  isStronglyCocartesian_toRight (i : Fin 3) := match i with
    | 0 => hx₂
    | 1 => hy₂
    | 2 => hz₂
  comparison (i : Fin 3) := match i with
    | 0 => c
    | 1 => c'
    | 2 => c''

end Triples

section Turns

variable {k : Type u} [Field k] {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {𝒜 : Prestack k → Type u₂}
  [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
  {F : TensorPullback 𝒜}
  (K : SheafColours P F (labelledSpreads X W) (firstLabels X W) (secondLabels X W)) {n m : ℕ}
  {A B : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))} {S : 𝒳}

/-- `z` is **the product of the sheaves** `x` and `y`, which belong to some of several colours with
the same labels. -/
def IsTurn (ψ : Fin m → Option (Fin 2)) (x : S ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A)
    (y : S ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B) (z : S ⟶ (K.colour ⟨n, Fin.elim0⟩).obj (A ⊗ B)) :
    Prop :=
  ∃ (hψ : ∀ j, ∃ i, ψ i = some j) (T : 𝒳) (a : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A)
    (b : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B)
    (ha : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b) (r : S ⟶ T),
    P.IsHomLift (joinColours n ψ hψ ≫ toPair n) r ∧ r ≫ a = x ∧ r ≫ b = y ∧ r ≫ K.inTurn ha hb = z

variable {ψ : Fin m → Option (Fin 2)} {x : S ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A}
  {y : S ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B}

/-- Sheaves of some of several colours have a product. -/
theorem exists_isTurn (hP : SplitsColours P) (hI : HasImages P) {φ φ' χ : Fin m → Option (Fin 1)}
    {hφ hφ'} (hx : P.IsStronglyCocartesian (joinColours n φ hφ) x)
    (hy : P.IsStronglyCocartesian (joinColours n φ' hφ') y) (hψ : ∀ j, ∃ i, ψ i = some j) (hχ)
    (ho : ∀ i i' j j', ψ i = some j → ψ i' = some j' → j < j' → i < i')
    (h : ∀ i, (ψ i).bind ![some (0 : Fin 1), none] = φ i ∧
      (ψ i).bind ![none, some (0 : Fin 1)] = φ' i ∧ (ψ i).bind ![some (0 : Fin 1), some 0] = χ i) :
    ∃ z, IsTurn K ψ x y z ∧ P.IsStronglyCocartesian (joinColours n χ hχ) z := by
  obtain ⟨T, a, b, ha, hb⟩ := hP.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K.obj_colour A) (K.obj_colour B)
  have e := joinColours_comp_keepLabels.{u + 1} (n := n) (hψ := hψ) (hφ := hφ) ho fun i => (h i).1
  have e' := joinColours_comp_keepFurther.{u + 1} (n := n) (hψ := hψ) (hφ := hφ') ho fun i =>
    (h i).2.1
  obtain ⟨r, ⟨hr, rfl, rfl⟩, -⟩ := hP.existsUnique ha hb (joinColours n ψ hψ ≫ toPair n)
    (e.symm ▸ hx.toIsHomLift) (e'.symm ▸ hy.toIsHomLift)
  have hr' := isStronglyCocartesian_of_pair hP ha hb hI hr (e.symm ▸ hx) (e'.symm ▸ hy)
  exact ⟨_, ⟨hψ, T, a, b, ha, hb, r, hr, rfl, rfl, rfl⟩, isStronglyCocartesian_comp hr'
    (K.isStronglyCocartesian_inTurn ha hb) (joinColours_comp_joinMarked ho fun i => (h i).2.2).symm⟩

variable (A B) in
/-- Three sheaves are three colours with the same labels. -/
theorem exists_triple (hT : HasTuples P) (E : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))) :
    ∃ (S : 𝒳) (x : S ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A) (y : S ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B)
      (z : S ⟶ (K.colour ⟨n, Fin.elim0⟩).obj E), P.obj S = sameColours n 3 ∧
        P.IsStronglyCocartesian (positionMap (sameColours n 3) (0 : Fin 3)) x ∧
        P.IsStronglyCocartesian (positionMap (sameColours n 3) (1 : Fin 3)) y ∧
        P.IsStronglyCocartesian (positionMap (sameColours n 3) (2 : Fin 3)) z := by
  obtain ⟨S, π, h, hπ⟩ := hT.exists_tuple (sameColours n 3) (fun (i : Fin 3) => match i with
    | 0 => (K.colour ⟨n, Fin.elim0⟩).obj A
    | 1 => (K.colour ⟨n, Fin.elim0⟩).obj B
    | 2 => (K.colour ⟨n, Fin.elim0⟩).obj E) fun (i : Fin 3) => match i with
    | 0 => K.obj_colour A
    | 1 => K.obj_colour B
    | 2 => K.obj_colour E
  exact ⟨S, π (0 : Fin 3), π (1 : Fin 3), π (2 : Fin 3), h, hπ (0 : Fin 3), hπ (1 : Fin 3),
    hπ (2 : Fin 3)⟩

end Turns

section Associativity

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {L : SheafReading hm X W P O}
  {F : TensorPullback (ColoursQCoh hm)} {hF : F = colourPullbacks hm} {n : ℕ} {S : 𝒳}
  {A B E : ColoursQCoh hm ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))}
  {x : S ⟶ ((L.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj A}
  {y : S ⟶ ((L.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj B}
  {z : S ⟶ ((L.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj E} {t t' u u'}

/-- Products of three sheaves are associative. -/
theorem IsTurn.assoc (hS : P.obj S = sameColours n 3)
    (h : IsTurn (L.sheafColours hF) ![some (0 : Fin 2), some 1, none] x y t)
    (h' : IsTurn (L.sheafColours hF) ![some (0 : Fin 2), some 0, some 1] t z u)
    (k : IsTurn (L.sheafColours hF) ![none, some (0 : Fin 2), some 1] y z t')
    (k' : IsTurn (L.sheafColours hF) ![some (0 : Fin 2), some 1, some 1] x t' u') :
    u ≫ ((L.sheafColours hF).colour _).map (α_ A B E).hom = u' := by
  obtain ⟨_, _, a₁, b₁, ha₁, hb₁, l, hl, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, a₂, b₂, ha₂, hb₂, m, hm, e₂, rfl, rfl⟩ := h'
  obtain ⟨_, _, a₃, b₃, ha₃, hb₃, r, hr, e₃, e₃', rfl⟩ := k
  obtain ⟨_, _, a₄, b₄, ha₄, hb₄, m', hm', e₄, e₄', rfl⟩ := k'
  exact (Category.assoc _ _ _).trans (L.inTurn_assoc hF ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ ha₄ hb₄ hS hl hr hm
    hm' e₂ e₃'.symm e₃.symm e₄ e₄')

end Associativity

namespace ColourComparison

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  {X : Over (Spec (CommRingCat.of k))} {W₁ W₂ : Prestack k} {n : ℕ}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead)

section Products

variable {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {K₁ : SheafColours P₁ F (labelledSpreads X W₁) (firstLabels X W₁) (secondLabels X W₁)}
  {K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)}
  {A₁ B₁ : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩))}
  {A₂ B₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩))}
  {c : SheafComparison R₁ R₂ K₁ K₂ A₁ A₂} {c' : SheafComparison R₁ R₂ K₁ K₂ B₁ B₂} {d} {S₁ : 𝒳₁}
  {S₂ : 𝒳₂} {m : ℕ} {ψ : Fin m → Option (Fin 2)} {x₁ : S₁ ⟶ _} {x₂ : S₂ ⟶ _} {y₁ y₂ z₁ z₂}

include hE H₁ H₂ in
/-- Comparisons that commute with arrows to two sheaves do so with the arrow to the product. -/
theorem IsProduct.commutes (h : IsProduct c c' d) (h₁ : IsTurn K₁ ψ x₁ y₁ z₁)
    (h₂ : IsTurn K₂ ψ x₂ y₂ z₂) {s : ColourComparison R₁ R₂ S₁ S₂} (hx : s.Commutes c x₁ x₂)
    (hy : s.Commutes c' y₁ y₂) : s.Commutes d z₁ z₂ := by
  obtain ⟨_, _, a₁, b₁, ha₁, hb₁, r₁, hr₁, rfl, rfl, rfl⟩ := h₁
  obtain ⟨_, _, a₂, b₂, ha₂, hb₂, r₂, hr₂, rfl, rfl, rfl⟩ := h₂
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ c c' hE H₁ H₂
  have hs : s.Commutes p r₁ r₂ := commutes_pair ha₁ hb₁ ha₂ hb₂ hE H₂ hp hp' hx hy
  exact fun {_ _} => hs.comp (h ha₁ hb₁ ha₂ hb₂ hp hp') hr₁ hr₂
    (K₁.isStronglyCocartesian_inTurn ha₁ hb₁).toIsHomLift
      (K₂.isStronglyCocartesian_inTurn ha₂ hb₂).toIsHomLift fun i =>
        (congrArg Option.isSome (index_joinMarked (allMarked n) i)).trans rfl

end Products

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {F : TensorPullback (ColoursQCoh hm)} {hF : F = colourPullbacks hm} {𝒞₁ 𝒞₂ : ℕ → Type*}
  [∀ n, Category* (𝒞₁ n)] [∀ n, Category* (𝒞₂ n)] {O₁ : ∀ n, 𝒞₁ n ⥤ FinPtd.{u + 1}}
  {O₂ : ∀ n, 𝒞₂ n ⥤ FinPtd.{u + 1}} {L₁ : SheafReading hm X W₁ P₁ O₁}
  {L₂ : SheafReading hm X W₂ P₂ O₂}
  {A₁ B₁ E₁ : ColoursQCoh hm ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩))}
  {A₂ B₂ E₂ : ColoursQCoh hm ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩))}
  {c : SheafComparison R₁ R₂ (L₁.sheafColours hF) (L₂.sheafColours hF) A₁ A₂}
  {c' : SheafComparison R₁ R₂ (L₁.sheafColours hF) (L₂.sheafColours hF) B₁ B₂}
  {c'' : SheafComparison R₁ R₂ (L₁.sheafColours hF) (L₂.sheafColours hF) E₁ E₂} {d d' e e'}

include hE H₁ H₂ in
/-- **Products of comparisons are associative.** -/
theorem IsProduct.assoc (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁) (hP₂ : SplitsColours P₂)
    (hT₁ : HasTuples P₁) (hT₂ : HasTuples P₂) (hd : IsProduct c c' d) (he : IsProduct d c'' e)
    (hd' : IsProduct c' c'' d') (he' : IsProduct c d' e') :
    e.trans (ofMap (L₂.sheafColours hF) (α_ A₂ B₂ E₂).hom) =
      (ofMap (L₁.sheafColours hF) (α_ A₁ B₁ E₁).hom).trans e' := by
  obtain ⟨S₁, x₁, y₁, z₁, h₁, hx₁, hy₁, hz₁⟩ := exists_triple (L₁.sheafColours hF) A₁ B₁ hT₁ E₁
  obtain ⟨S₂, x₂, y₂, z₂, h₂, hx₂, hy₂, hz₂⟩ := exists_triple (L₂.sheafColours hF) A₂ B₂ hT₂ E₂
  obtain ⟨p, hp, -⟩ := (tripleLetters hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ c c' c'').existsUnique hE H₁ H₂ h₁ h₂
  rw [positionMap_sameColours] at hx₁ hy₁ hz₁ hx₂ hy₂ hz₂
  obtain ⟨t₁, l₁, k₁⟩ := exists_isTurn (L₁.sheafColours hF)
    (ψ := ![some (0 : Fin 2), some 1, none]) (χ := ![some (0 : Fin 1), some 0, none]) hP₁
      hT₁.hasImages hx₁ hy₁ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t₂, l₂, k₂⟩ := exists_isTurn (L₂.sheafColours hF)
    (ψ := ![some (0 : Fin 2), some 1, none]) (χ := ![some (0 : Fin 1), some 0, none]) hP₂
      hT₂.hasImages hx₂ hy₂ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u₁, m₁, j₁⟩ := exists_isTurn (L₁.sheafColours hF)
    (ψ := ![some (0 : Fin 2), some 0, some 1]) (χ := ![some (0 : Fin 1), some 0, some 0]) hP₁
      hT₁.hasImages k₁ hz₁ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u₂, m₂, j₂⟩ := exists_isTurn (L₂.sheafColours hF)
    (ψ := ![some (0 : Fin 2), some 0, some 1]) (χ := ![some (0 : Fin 1), some 0, some 0]) hP₂
      hT₂.hasImages k₂ hz₂ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t₁', l₁', k₁'⟩ := exists_isTurn (L₁.sheafColours hF)
    (ψ := ![none, some (0 : Fin 2), some 1]) (χ := ![none, some (0 : Fin 1), some 0]) hP₁
      hT₁.hasImages hy₁ hz₁ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t₂', l₂', k₂'⟩ := exists_isTurn (L₂.sheafColours hF)
    (ψ := ![none, some (0 : Fin 2), some 1]) (χ := ![none, some (0 : Fin 1), some 0]) hP₂
      hT₂.hasImages hy₂ hz₂ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u₁', m₁', -⟩ := exists_isTurn (L₁.sheafColours hF)
    (ψ := ![some (0 : Fin 2), some 1, some 1]) (χ := ![some (0 : Fin 1), some 0, some 0]) hP₁
      hT₁.hasImages hx₁ k₁' (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u₂', m₂', -⟩ := exists_isTurn (L₂.sheafColours hF)
    (ψ := ![some (0 : Fin 2), some 1, some 1]) (χ := ![some (0 : Fin 1), some 0, some 0]) hP₂
      hT₂.hasImages hx₂ k₂' (by decide) (by decide) (by decide) (by decide)
  have h₃ := (L₂.sheafColours hF).isHomLift_map (α_ A₂ B₂ E₂).hom
  have h₄ (i : Fin 3) : ![some (0 : Fin 1), some 0, some 0] i = some 0 := match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have hpd : p.Commutes d t₁ t₂ := hd.commutes hE H₁ H₂ l₁ l₂ (hp (0 : Fin 3)) (hp (1 : Fin 3))
  have hpd' : p.Commutes d' t₁' t₂' :=
    hd'.commutes hE H₁ H₂ l₁' l₂' (hp (1 : Fin 3)) (hp (2 : Fin 3))
  have hpe : p.Commutes e u₁ u₂ := he.commutes hE H₁ H₂ m₁ m₂ hpd (hp (2 : Fin 3))
  have hpe' : p.Commutes e' u₁' u₂' := he'.commutes hE H₁ H₂ m₁' m₂' (hp (0 : Fin 3)) hpd'
  rw [← l₁.assoc h₁ m₁ l₁' m₁', ← l₂.assoc h₂ m₂ l₂' m₂'] at hpe'
  exact (existsUnique_product hE H₁ H₂ hP h₄ p j₁ (j₂.toIsHomLift.comp_right_id h₃)).unique
    (hpe.trans_ofHom h₃) (hpe'.ofHom_trans ((L₁.sheafColours hF).isHomLift_map (α_ A₁ B₁ E₁).hom))

end ColourComparison

end MainEquivalence

end SatakeTheory

end
