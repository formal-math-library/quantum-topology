import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ReadProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.RepeatedColours

/-!
# Associativity of the products of sheaves with the same labels

Let objects over colours with labels be read as tuples of sheaves.  Then the products of three
sheaves with the same labels, in both brackets, are the same colour.

## Main results

* `SatakeTheory.CoarseFunctor.SheafReading.inTurn_assoc`: products of sheaves with the same labels are
  associative, as colours.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
  LanglandsStatement LanglandsSpectral.RankOne MonoidalCategory Opposite SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

namespace CommonLabels

/-- Colours with the same labels. -/
abbrev same (n m : ℕ) : CommonLabels.{u + 1} (Fin (n + 1)) where
  colours := sameColours n m
  cluster _ _ _ := trivial
  mark _ i := i

/-- Two colours with the same labels. -/
abbrev samePair (n : ℕ) : CommonLabels.{u + 1} (Fin (n + 1)) :=
  (relabel (Hom.label ((joinMarks.{u + 1} n).app (allMarked n)))).obj
    (pair (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩))

/-- Colours with the same labels are joined to two of them. -/
def toSamePair {n m : ℕ} (φ : Fin m → Option (Fin 2)) (hφ : ∀ j, ∃ i, φ i = some j) :
    same.{u} n m ⟶ samePair n :=
  ⟨joinColours n φ hφ ≫ toPair n, fun a (b : Fin 2) h i => by
    obtain ⟨c, hc, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h
    obtain rfl : c = b := Option.some_injective _ hb
    refine (congrArg ((samePair n).mark c)
      (FactorisationOperad.compLabel_eq (joinColours n φ hφ) (toPair n) hc hb i)).trans ?_
    match c with
    | 0 => exact label_joinMarks_left.{u} n i
    | 1 => exact label_joinMarks_right.{u} n i⟩

/-- The first one of two colours with the same labels. -/
def sameFirst (n : ℕ) : samePair.{u} n ⟶ whole n :=
  ⟨keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩), fun (a : Fin 2) (b : Fin 1) h i => by
    match a with
    | 0 => exact (label_joinMarks_left.{u} n i).symm
    | 1 => exact nomatch h⟩

/-- The second one of two colours with the same labels. -/
def sameSecond (n : ℕ) : samePair.{u} n ⟶ whole n :=
  ⟨keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩), fun (a : Fin 2) (b : Fin 1) h i => by
    match a with
    | 0 => exact nomatch h
    | 1 => exact (label_joinMarks_right.{u} n i).symm⟩

/-- Two colours with the same labels come together. -/
def sameJoin (n : ℕ) : samePair.{u} n ⟶ whole n :=
  (relabel (Hom.label ((joinMarks.{u + 1} n).app (allMarked n)))).map
    (convolve (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) ≫ ofMap ((joinMarks n).app (allMarked n))

/-- Colours that are joined in their order to two of them and then to one. -/
theorem toSamePair_comp_sameJoin {n m : ℕ} {φ : Fin (m + 1) → Option (Fin 2)} {hφ}
    (h : ∀ i, (φ i).bind ![some (0 : Fin 1), some 0] = some 0)
    (hm : ∀ i i' j j', φ i = some j → φ i' = some j' → j < j' → i < i') :
    (toSamePair.{u} (n := n) φ hφ ≫ sameJoin n).1 = joinColours n (fun _ => some (0 : Fin 1))
      fun j => ⟨0, congrArg some (Subsingleton.elim _ j)⟩ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) toPair_comp_joinMarked).trans
    (joinColours_comp n h hm))

end CommonLabels

open CommonLabels

namespace SheafReading

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}

section

variable {R : SheafReading hm X W P O} {n : ℕ}
  {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}

/-- Products are natural in the source. -/
theorem ReadsProduct.comp {x y : BaseChange (CommonLabels.forget (Fin (n + 1))) P}
    {φ : x ⟶ (R.point n).obj A} {ψ : x ⟶ (R.point n).obj B} {χ : x ⟶ (R.point n).obj (A ⊗ B)}
    (h : ReadsProduct φ ψ χ) (f : y ⟶ x) {φ' : y ⟶ (R.point n).obj A} {ψ' : y ⟶ (R.point n).obj B}
    {χ' : y ⟶ (R.point n).obj (A ⊗ B)} (hφ : φ'.total = f.total ≫ φ.total)
    (hψ : ψ'.total = f.total ≫ ψ.total) (hχ : χ'.total = f.total ≫ χ.total) :
    ReadsProduct φ' ψ' χ' := by
  obtain rfl : φ' = f ≫ φ := CommonLabels.hom_ext hφ
  obtain rfl : ψ' = f ≫ ψ := CommonLabels.hom_ext hψ
  obtain rfl : χ' = f ≫ χ := CommonLabels.hom_ext hχ
  exact (IsCombination.comp h ((R.read n).map f)).of_eq (R.readTo_comp _ _) (R.readTo_comp _ _)
    (R.readTo_comp _ _)

variable (R) in
/-- The maps from a pair of colours to the two sheaves and to their product. -/
theorem exists_readsProduct {F : TensorPullback (ColoursQCoh hm)} (hF : F = colourPullbacks hm)
    {T : 𝒳} {a : T ⟶ (R.colour n).obj A} {b : T ⟶ (R.colour n).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b)
    (h : P.obj T = (samePair.{u} n).colours) :
    ∃ (φ : (⟨samePair n, T, h⟩ : BaseChange _ P) ⟶ (R.point n).obj A)
      (ψ : (⟨samePair n, T, h⟩ : BaseChange _ P) ⟶ (R.point n).obj B)
      (χ : (⟨samePair n, T, h⟩ : BaseChange _ P) ⟶ (R.point n).obj (A ⊗ B)),
      φ.total = a ∧ ψ.total = b ∧ χ.total = (R.sheafColours hF).inTurn ha hb ∧
        χ.base = sameJoin n ∧ ReadsProduct φ ψ χ :=
  ⟨⟨sameFirst n, a, ha.toIsHomLift⟩, ⟨sameSecond n, b, hb.toIsHomLift⟩,
    ⟨sameJoin n, (R.sheafColours hF).inTurn ha hb,
      ((R.sheafColours hF).isStronglyCocartesian_inTurn ha hb).toIsHomLift⟩, rfl, rfl, rfl, rfl,
        R.readsProduct_inTurn hF ha hb h rfl rfl rfl⟩

end

variable (R : SheafReading hm X W P O) {F : TensorPullback (ColoursQCoh hm)}
  (hF : F = colourPullbacks hm) {n : ℕ}
  {A B E : ColoursQCoh hm ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))} {T T₁ T₂ T₃ T₄ : 𝒳}
  {a₁ : T₁ ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj A}
  {b₁ : T₁ ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj B}
  {a₂ : T₂ ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj (A ⊗ B)}
  {b₂ : T₂ ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj E}
  {a₃ : T₃ ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj B}
  {b₃ : T₃ ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj E}
  {a₄ : T₄ ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj A}
  {b₄ : T₄ ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj (B ⊗ E)}
  (ha₁ : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₁)
  (hb₁ : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₁)
  (ha₂ : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₂)
  (hb₂ : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₂)
  (ha₃ : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₃)
  (hb₃ : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₃)
  (ha₄ : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a₄)
  (hb₄ : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b₄)

/-- **Products of sheaves with the same labels are associative**, as colours. -/
theorem inTurn_assoc (hT : P.obj T = sameColours n 3) {l : T ⟶ T₁} {r : T ⟶ T₃} {m : T ⟶ T₂}
    {m' : T ⟶ T₄} {h₁ h₂ h₃ h₄}
    (hl : P.IsHomLift (joinColours n ![some (0 : Fin 2), some 1, none] h₁ ≫ toPair n) l)
    (hr : P.IsHomLift (joinColours n ![none, some (0 : Fin 2), some 1] h₂ ≫ toPair n) r)
    (hm : P.IsHomLift (joinColours n ![some (0 : Fin 2), some 0, some 1] h₃ ≫ toPair n) m)
    (hm' : P.IsHomLift (joinColours n ![some (0 : Fin 2), some 1, some 1] h₄ ≫ toPair n) m')
    (hm₁ : m ≫ a₂ = l ≫ (R.sheafColours hF).inTurn ha₁ hb₁) (hm₂ : m ≫ b₂ = r ≫ b₃)
    (h : l ≫ b₁ = r ≫ a₃) (hm₃ : m' ≫ a₄ = l ≫ a₁)
    (hm₄ : m' ≫ b₄ = r ≫ (R.sheafColours hF).inTurn ha₃ hb₃) :
    m ≫ (R.sheafColours hF).inTurn ha₂ hb₂ ≫ ((R.sheafColours hF).colour _).map (α_ A B E).hom =
      m' ≫ (R.sheafColours hF).inTurn ha₄ hb₄ := by
  have key {T : 𝒳} {A} {a : T ⟶ ((R.sheafColours hF).colour ⟨n, Fin.elim0⟩).obj A}
      (ha : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a) :
      P.obj T = (samePair.{u} n).colours :=
    @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ ha.toIsHomLift
  obtain ⟨φ₁, ψ₁, χ₁, e₁, e₁', e₁'', -, p₁⟩ := R.exists_readsProduct hF ha₁ hb₁ (key ha₁)
  obtain ⟨φ₂, ψ₂, χ₂, e₂, e₂', e₂'', j₂, p₂⟩ := R.exists_readsProduct hF ha₂ hb₂ (key ha₂)
  obtain ⟨φ₃, ψ₃, χ₃, e₃, e₃', e₃'', -, p₃⟩ := R.exists_readsProduct hF ha₃ hb₃ (key ha₃)
  obtain ⟨φ₄, ψ₄, χ₄, e₄, e₄', e₄'', j₄, p₄⟩ := R.exists_readsProduct hF ha₄ hb₄ (key ha₄)
  let x : BaseChange (CommonLabels.forget (Fin (n + 1))) P := ⟨same n 3, T, hT⟩
  let L : x ⟶ (⟨samePair n, T₁, key ha₁⟩ : BaseChange _ P) := ⟨toSamePair _ h₁, l, hl⟩
  let K : x ⟶ (⟨samePair n, T₃, key ha₃⟩ : BaseChange _ P) := ⟨toSamePair _ h₂, r, hr⟩
  let M : x ⟶ (⟨samePair n, T₂, key ha₂⟩ : BaseChange _ P) := ⟨toSamePair _ h₃, m, hm⟩
  let M' : x ⟶ (⟨samePair n, T₄, key ha₄⟩ : BaseChange _ P) := ⟨toSamePair _ h₄, m', hm'⟩
  have q₁ := p₁.comp L (φ' := L ≫ φ₁) (ψ' := L ≫ ψ₁) (χ' := L ≫ χ₁) rfl rfl rfl
  have q₂ := p₂.comp M (φ' := L ≫ χ₁) (ψ' := K ≫ ψ₃) (χ' := M ≫ χ₂)
    ((congrArg (l ≫ ·) e₁'').trans (hm₁.symm.trans (congrArg (m ≫ ·) e₂).symm))
    ((congrArg (r ≫ ·) e₃').trans (hm₂.symm.trans (congrArg (m ≫ ·) e₂').symm)) rfl
  have q₃ := p₃.comp K (φ' := L ≫ ψ₁) (ψ' := K ≫ ψ₃) (χ' := K ≫ χ₃)
    ((congrArg (l ≫ ·) e₁').trans (h.trans (congrArg (r ≫ ·) e₃).symm)) rfl rfl
  have q₄ := p₄.comp M' (φ' := L ≫ φ₁) (ψ' := K ≫ χ₃) (χ' := M' ≫ χ₄)
    ((congrArg (l ≫ ·) e₁).trans (hm₃.symm.trans (congrArg (m' ≫ ·) e₄).symm))
    ((congrArg (r ≫ ·) e₃'').trans (hm₄.symm.trans (congrArg (m' ≫ ·) e₄').symm)) rfl
  have hb : ((M ≫ χ₂) ≫ (R.point n).map (α_ A B E).hom).base = (M' ≫ χ₄).base :=
    (Category.comp_id _).trans ((congrArg (toSamePair _ h₃ ≫ ·) j₂).trans (Eq.trans
      (Subtype.ext ((toSamePair_comp_sameJoin (by decide) (by decide)).trans
        (toSamePair_comp_sameJoin (by decide) (by decide)).symm))
          (congrArg (toSamePair _ h₄ ≫ ·) j₄).symm))
  have e₅ : ((M ≫ χ₂) ≫ (R.point n).map (α_ A B E).hom).total =
      (m ≫ (R.sheafColours hF).inTurn ha₂ hb₂) ≫ (R.colour n).map (α_ A B E).hom :=
    congrArg (fun f => (m ≫ f) ≫ (R.colour n).map (α_ A B E).hom) e₂''
  exact (Category.assoc _ _ _).symm.trans (e₅.symm.trans ((congrArg BaseChange.Hom.total
    (R.readTo_injective hb ((R.readTo_map _ _).trans (IsCombination.assoc q₁ q₃ q₂ q₄)))).trans
      (congrArg (m' ≫ ·) e₄'')))

end SheafReading

end SatakeTheory.CoarseFunctor

end
