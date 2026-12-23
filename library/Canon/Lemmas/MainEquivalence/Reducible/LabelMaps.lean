import Canon.BraidRep.Basic
import Canon.Lemmas.MainEquivalence.Reducible.ExchangedFactors
import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Functors that agree on labels

Let `Ψ : 𝒟 ⥤ 𝒞` be a monoidal functor and `C : 𝒲 ⥤ 𝒞` an oplax monoidal one, with maps
`Ψ (e J) ⟶ C (j J)`.  For local systems on a curve the objects of `𝒟` are labels at a point `x` of
the curve, and `C W` is the integral over the curve of a label that moves; some labels at `x` map to
such an integral.

Products of labels are joined by maps of labels, by exchanges, by labels at `x` that begin to move,
and by moving labels that come together.  We say what it means for two functors to agree on all
products of labels, with all maps that are built from these.

## Main definitions

* `SatakeTheory.MainEquivalence.labelProduct`: products of labels.
* `SatakeTheory.MainEquivalence.IsLabelMap`: the maps that are built from the labels.
* `SatakeTheory.MainEquivalence.AgreeOnLabels`: functors that agree on products of labels.
* `SatakeTheory.MainEquivalence.AgreeOnTuples`: functors that agree on products of tuples of labels.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒟 𝒲 𝒥 𝒞 𝒰 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲]
  [MonoidalCategory 𝒲] [Category* 𝒥] [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
  [Category* 𝒰]

section Trees

/-- **Products of labels** at a point and of labels that move. -/
abbrev labelProduct (Ψ : 𝒟 ⥤ 𝒞) (C : 𝒲 ⥤ 𝒞) : FreeMonoidalCategory (𝒟 ⊕ 𝒲) → 𝒞 :=
  FreeMonoidalCategory.projectObj (Sum.elim Ψ.obj C.obj)

/-- A label at the point. -/
abbrev fixedLabel (K : 𝒟) : FreeMonoidalCategory (𝒟 ⊕ 𝒲) := .of (.inl K)

/-- A label that moves. -/
abbrev movingLabel (W : 𝒲) : FreeMonoidalCategory (𝒟 ⊕ 𝒲) := .of (.inr W)

/-- The powers of a label that moves. -/
def movingPower (W : 𝒲) : ℕ → FreeMonoidalCategory (𝒟 ⊕ 𝒲)
  | 0 => .unit
  | n + 1 => .tensor (movingLabel W) (movingPower W n)

/-- The powers of a label that moves, as tensor powers. -/
def movingPowerIso (Ψ : 𝒟 ⥤ 𝒞) (C : 𝒲 ⥤ 𝒞) (W : 𝒲) :
    ∀ n, labelProduct Ψ C (movingPower W n) ≅ tensorPow (C.obj W) n
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso (C.obj W) (movingPowerIso Ψ C W n)

variable {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟}
  {j : 𝒥 ⥤ 𝒲} (ι : e ⋙ Ψ ⟶ j ⋙ C)

/-- **Maps of products of labels**: they are built from maps of labels, products of labels at the
point, labels that begin to move, and moving labels that come together. -/
inductive IsLabelMap : ∀ {s t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)},
    (labelProduct Ψ C s ⟶ labelProduct Ψ C t) → Prop
  | id (s) : IsLabelMap (s := s) (t := s) (𝟙 _)
  | comp {r s t} {f : labelProduct Ψ C r ⟶ labelProduct Ψ C s}
      {g : labelProduct Ψ C s ⟶ labelProduct Ψ C t} (hf : IsLabelMap f) (hg : IsLabelMap g) :
      IsLabelMap (f ≫ g)
  | tensor {s t s' t'} {f : labelProduct Ψ C s ⟶ labelProduct Ψ C t}
      {f' : labelProduct Ψ C s' ⟶ labelProduct Ψ C t'} (hf : IsLabelMap f) (hf' : IsLabelMap f') :
      IsLabelMap (s := .tensor s s') (t := .tensor t t') (f ⊗ₘ f')
  | associator (r s t) : IsLabelMap (s := .tensor (.tensor r s) t) (t := .tensor r (.tensor s t))
      (α_ _ _ _).hom
  | associator_inv (r s t) : IsLabelMap (s := .tensor r (.tensor s t))
      (t := .tensor (.tensor r s) t) (α_ _ _ _).inv
  | leftUnitor (s) : IsLabelMap (s := .tensor .unit s) (t := s) (λ_ _).hom
  | leftUnitor_inv (s) : IsLabelMap (s := s) (t := .tensor .unit s) (λ_ _).inv
  | braiding (s t) : IsLabelMap (s := .tensor s t) (t := .tensor t s) (β_ _ _).hom
  | fixed {K K' : 𝒟} (f : K ⟶ K') :
      IsLabelMap (s := fixedLabel K) (t := fixedLabel K') (Ψ.map f)
  | moving {W W' : 𝒲} (f : W ⟶ W') :
      IsLabelMap (s := movingLabel W) (t := movingLabel W') (C.map f)
  | unit : IsLabelMap (s := .unit) (t := fixedLabel (𝟙_ 𝒟)) (ε Ψ)
  | counit : IsLabelMap (s := fixedLabel (𝟙_ 𝒟)) (t := .unit) (η Ψ)
  | mul (K K' : 𝒟) : IsLabelMap (s := .tensor (fixedLabel K) (fixedLabel K'))
      (t := fixedLabel (K ⊗ K')) (μ Ψ K K')
  | comul (K K' : 𝒟) : IsLabelMap (s := fixedLabel (K ⊗ K'))
      (t := .tensor (fixedLabel K) (fixedLabel K')) (δ Ψ K K')
  | insert (J : 𝒥) : IsLabelMap (s := fixedLabel (e.obj J)) (t := movingLabel (j.obj J)) (ι.app J)
  | join (W W' : 𝒲) : IsLabelMap (s := movingLabel (W ⊗ W'))
      (t := .tensor (movingLabel W) (movingLabel W')) (δ C W W')

/-- Two functors **agree on labels**, with all maps that are built from labels. -/
def AgreeOnLabels (F F' : 𝒞 ⥤ 𝒰) : Prop :=
  ∃ φ : ∀ s, F.obj (labelProduct Ψ C s) ≅ F'.obj (labelProduct Ψ C s),
    ∀ {s t} {f : labelProduct Ψ C s ⟶ labelProduct Ψ C t}, IsLabelMap ι f →
      F.map f ≫ (φ t).hom = (φ s).hom ≫ F'.map f

end Trees

section Tuples

variable (Ψ : 𝒟 ⥤ 𝒞) (C : 𝒲 ⥤ 𝒞)

/-- The products of a label at the point with a tuple of labels that move. -/
abbrev tupleProducts (n : ℕ) : 𝒟 × (Fin n → 𝒲) ⥤ 𝒞 :=
  Ψ.prod (Functor.pi (fun _ => C) ⋙ tensorTuples 𝒞 n) ⋙ MonoidalCategory.tensor 𝒞

variable {Ψ C} [Ψ.OplaxMonoidal] [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟}
  {j : 𝒥 ⥤ 𝒲} (ι : e ⋙ Ψ ⟶ j ⋙ C)

/-- Two functors **agree on products of tuples** of labels, with neighbouring labels that change
places, labels that begin to move and labels that come together. -/
def AgreeOnTuples (F F' : 𝒞 ⥤ 𝒰) : Prop :=
  ∃ Φ : ∀ n, tupleProducts Ψ C n ⋙ F ≅ tupleProducts Ψ C n ⋙ F',
    (∀ (n : ℕ) (i : Fin n) (K : 𝒟) (W : Fin (n + 1) → 𝒲),
      F.map (Ψ.obj K ◁ exchangeFactors i fun j => C.obj (W j)) ≫
          (Φ (n + 1)).hom.app (K, W ∘ exchangeIndex i) =
        (Φ (n + 1)).hom.app (K, W) ≫ F'.map (Ψ.obj K ◁ exchangeFactors i fun j => C.obj (W j))) ∧
    (∀ (n : ℕ) (K : 𝒟) (J : 𝒥) (W : Fin n → 𝒲),
      let m := (δ Ψ K (e.obj J) ≫ Ψ.obj K ◁ ι.app J) ▷ tensorTuple (fun i => C.obj (W i)) ≫
        (α_ _ _ _).hom
      F.map m ≫ (Φ (n + 1)).hom.app (K, Fin.cons (j.obj J) W) =
        (Φ n).hom.app (K ⊗ e.obj J, W) ≫ F'.map m) ∧
    ∀ (n : ℕ) (K : 𝒟) (W₀ W₁ : 𝒲) (W : Fin n → 𝒲),
      let m := Ψ.obj K ◁ (δ C W₀ W₁ ▷ tensorTuple (fun j => C.obj (W j)) ≫ (α_ _ _ _).hom)
      F.map m ≫ (Φ (n + 2)).hom.app (K, Fin.cons W₀ (Fin.cons W₁ W)) =
        (Φ (n + 1)).hom.app (K, Fin.cons (W₀ ⊗ W₁) W) ≫ F'.map m

end Tuples

end SatakeTheory.MainEquivalence

end
