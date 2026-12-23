import Canon.Lemmas.MainEquivalence.Reducible.DualPairs
import Canon.Lemmas.MainEquivalence.Reducible.Transfers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Values as colimits of values at deep objects

Let `e ⊣ S` be functors between `𝒞` and a monoidal category such that `S (e B)` is `B ⊗ A`, and let
`M` be the colimit of objects `Q d ⊗ B d`.  On bounded objects the maps from an object `I` to
`Q d ⊗ S F` see, for large `d`, only the reflection of `F` to a class `𝒪 d`; there they are the maps
from `e (D d)`.  If the maps from `e (D d)` and `e (B d)` to objects of `𝒪 d` are those from `R d z`
and `R d Z` to their restrictions, then the maps from `e I` to `e M` are those from `z` to `Z`.

## Main definitions

* `SatakeTheory.MainEquivalence.multipleStep`: the steps of the colimit.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_eq_of_telescope`, `injective_map_of_telescope`: elements of
  the value at a telescope.
* `SatakeTheory.MainEquivalence.exists_addEquiv_of_isDualPair`: the values.
-/

universe t t' w v u

open CategoryTheory Filter Function Limits MonoidalCategory Opposite Pretriangulated Triangulated
open Triangulated.CompactThick (stepTo stepTo_comp stepTo_self telescopeMap)

namespace SatakeTheory.MainEquivalence

section Steps

variable {𝒞 : Type*} [Category* 𝒞] {W : 𝒞 ⥤ 𝒞}
  {𝒮 : Type*} [Category.{w} 𝒮] [MonoidalCategory 𝒮] {S : 𝒞 ⥤ 𝒮} {V : 𝒮}
  (w : W ⋙ S ≅ S ⋙ tensorLeft V) {Q : ℕ → 𝒮} (κ : ∀ d, Q d ⟶ Q (d + 1) ⊗ V)

/-- The steps of the multiples with `Q`. -/
def multipleStep (d : ℕ) : S ⋙ tensorLeft (Q d) ⟶ W ⋙ S ⋙ tensorLeft (Q (d + 1)) where
  app F := κ d ▷ S.obj F ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ w.inv.app F
  naturality F F' f := by
    have h : V ◁ S.map f ≫ w.inv.app F' = w.inv.app F ≫ S.map (W.map f) := w.inv.naturality f
    change Q d ◁ S.map f ≫ κ d ▷ S.obj F' ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ w.inv.app F' =
      (κ d ▷ S.obj F ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ w.inv.app F) ≫ Q (d + 1) ◁ S.map (W.map f)
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← h]
    simp only [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc]
    rw [← whisker_exchange_assoc]

/-- The steps, read in multiples of `A`. -/
theorem multipleStep_comp (d : ℕ) {F F' : 𝒞} {g : W.obj F ⟶ F'} {A B B' : 𝒮} {b : V ⊗ B ⟶ B'}
    (ω : S.obj F ⟶ B ⊗ A) (ω' : S.obj F' ⟶ B' ⊗ A)
    (h : S.map g ≫ ω' = w.hom.app F ≫ V ◁ ω ≫ (α_ _ _ _).inv ≫ b ▷ A) :
    (multipleStep w κ d).app F ≫ Q (d + 1) ◁ S.map g ≫ Q (d + 1) ◁ ω' ≫ (α_ _ _ _).inv =
      Q d ◁ ω ≫ (α_ _ _ _).inv ≫ (κ d ▷ B ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ b) ▷ A := by
  have h : w.inv.app F ≫ S.map g ≫ ω' = V ◁ ω ≫ (α_ _ _ _).inv ≫ b ▷ A := by
    rw [h, Iso.inv_hom_id_app_assoc]
  change (κ d ▷ S.obj _ ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ w.inv.app _) ≫ Q (d + 1) ◁ S.map _ ≫
    Q (d + 1) ◁ ω' ≫ (α_ _ _ _).inv = _
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_middle, ← associator_inv_naturality_left_assoc]
  simp

end Steps

section Telescope

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{t} C] {W : ℕ → C}
  {s : ∀ n, W n ⟶ W (n + 1)} {Z : C} {a : (∐ fun n : ULift.{t} ℕ => W n.down) ⟶ Z}
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {b : Z ⟶ (∐ fun n : ULift.{t} ℕ => W n.down)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C) (F : C ⥤ AddCommGrpCat.{t'})
  [F.IsHomological] [PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) F] {M : C} {φ : Z ⟶ M}
  (hφ : Bijective (F.map φ)) {r : ∀ n, W n ⟶ M}
  (hr : ∀ n, Sigma.ι (fun n : ULift.{t} ℕ => W n.down) ⟨n⟩ ≫ a ≫ φ = r n)

include hT hφ hr

/-- Elements of the value at the colimit come from late terms of the sequence. -/
theorem exists_map_eq_of_telescope (x : F.obj M) (n : ℕ) : ∃ d ≥ n, ∃ y, F.map (r d) y = x := by
  obtain ⟨z, rfl⟩ := hφ.2 x
  obtain ⟨m, y, rfl⟩ := CoarseFunctor.exists_map_telescope_eq hT F z
  refine ⟨max n m, le_max_left _ _, F.map (stepTo W s m (max n m)) y, ?_⟩
  have h : stepTo W s m (max n m) ≫ Sigma.ι (fun n : ULift.{t} ℕ => W n.down) ⟨max n m⟩ ≫ a =
      Sigma.ι (fun n : ULift.{t} ℕ => W n.down) ⟨m⟩ ≫ a :=
    CoarseFunctor.stepTo_ι_comp (comp_distTriang_mor_zero₁₂ _ hT) (le_max_right n m)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← hr, ← h]
  simp only [Category.assoc]

/-- If the steps are injective, so are the maps to the colimit. -/
theorem injective_map_of_telescope (n : ℕ) (h : ∀ d ≥ n, Injective (F.map (s d))) :
    Injective (F.map (r n)) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  rw [← hr, ← Category.assoc, Functor.map_comp_apply] at hy
  obtain ⟨m, hm, h₀⟩ := CoarseFunctor.exists_map_step_eq_zero hT F
    ((injective_iff_map_eq_zero (F.map φ).hom).1 hφ.1 _ hy)
  induction m, hm using Nat.le_induction with
  | base => rwa [stepTo_self, CategoryTheory.Functor.map_id] at h₀
  | succ m hm ih =>
    rw [← stepTo_comp W s hm, Functor.map_comp_apply] at h₀
    exact ih ((injective_iff_map_eq_zero (F.map (s m)).hom).1 (h m hm) _ h₀)

end Telescope

section Values

variable {𝒥 𝒞 : Type*} [Category.{w} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] {s : TStructure 𝒞}
  {𝒪 : ℕ → ObjectProperty 𝒞} [∀ d, (𝒪 d).IsStableUnderShift ℤ]
  (h𝒪 : ∀ᶠ d in atTop, ∀ F, ∃ (A T : 𝒞) (a : A ⟶ F) (r : F ⟶ T) (δ : T ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk a r δ ∈ distTriang 𝒞 ∧ 𝒪 d T ∧ (𝒪 d).leftOrthogonal A)
  (h𝒪' : ∀ d b T, 𝒪 d T → 𝒪 d ((s.truncGT b).obj T))
  -- the functor to sheaves, its left adjoint, and the Hecke functor
  {𝒮 : Type*} [Category.{w} 𝒮] [Preadditive 𝒮] [HasZeroObject 𝒮] [HasShift 𝒮 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒮 n).Additive] [Pretriangulated 𝒮] [MonoidalCategory 𝒮]
  {S : 𝒞 ⥤ 𝒮} [S.CommShift ℤ] [S.IsTriangulated] {e : 𝒮 ⥤ 𝒞} [e.Additive] (adj : e ⊣ S)
  {I V A : 𝒮} (ν : e ⋙ S ≅ tensorRight A) {W W' : 𝒞 ⥤ 𝒞} (adjW : W ⊣ W')
  (hW : ∀ᶠ d in atTop, ∀ T, 𝒪 (d + 1) T → 𝒪 d (W'.obj T)) (w : W ⋙ S ≅ S ⋙ tensorLeft V)
  -- lines of degree `d`
  {Q : ℕ → 𝒮} [∀ d, (tensorLeft (Q d)).CommShift ℤ] [∀ d, (tensorLeft (Q d)).IsTriangulated]
  (κ : ∀ d, Q d ⟶ Q (d + 1) ⊗ V) {D : ℕ → 𝒮} {p : ∀ d, V ⊗ D d ⟶ D (d + 1)}
  {q : ∀ d, I ⟶ Q d ⊗ D d}
  (hq : ∀ d, q d ≫ κ d ▷ D d ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ p d = q (d + 1))
  {m : ∀ d, W.obj (e.obj (D d)) ⟶ e.obj (D (d + 1))}
  (hm : ∀ d, V ◁ adj.unit.app (D d) ≫ w.inv.app _ ≫ S.map (m d) = p d ≫ adj.unit.app (D (d + 1)))
  (hS : ∀ b, ∀ᶠ d in atTop, ∀ A, s.le b A → (𝒪 d).leftOrthogonal A →
    ∀ f : I ⟶ Q d ⊗ S.obj A, f = 0)
  (hS' : ∀ b, ∀ᶠ d in atTop, ∀ T, s.le b T → 𝒪 d T →
    Bijective fun f : D d ⟶ S.obj T => q d ≫ Q d ◁ f)
  -- sheaves
  {B : ℕ → 𝒥 → 𝒮} {b : ∀ d a, V ⊗ B d a ⟶ B (d + 1) a}
  {g : ∀ d a, W.obj (e.obj (B d a)) ⟶ e.obj (B (d + 1) a)}
  {ω : ∀ d a, S.obj (e.obj (B d a)) ≅ B d a ⊗ A} {M : 𝒥 → 𝒮} {ρ : ∀ d a, Q d ⊗ B d a ⟶ M a}
  (hM : ∀ a (v : I ⟶ M a ⊗ A), ∃ᶠ d in atTop,
    ∃ v' : I ⟶ (Q d ⊗ B d a) ⊗ A, v' ≫ ρ d a ▷ A = v)
  (hM' : ∀ a, ∀ᶠ n in atTop, (∀ d ≥ n, ∀ v : I ⟶ (Q d ⊗ B d a) ⊗ A,
      v ≫ (κ d ▷ B d a ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ b d a) ▷ A = 0 → v = 0) →
    ∀ v : I ⟶ (Q n ⊗ B n a) ⊗ A, v ≫ ρ n a ▷ A = 0 → v = 0)
  -- the transfer
  {U : 𝒥 → Type*} [∀ a, AddCommGroup (U a)]
  (Φ : ∀ d a, U a → ∀ {T : 𝒞}, (e.obj (B d a) ⟶ T) → (e.obj (D d) ⟶ T))

include h𝒪 h𝒪' ν hW hq hm hS hS' hM hM' in
/-- Maps from `e I` to `e M` are the elements of `U` if these turn maps from `e (B d)` to objects of
`𝒪 d` into maps from `e (D d)`. -/
theorem exists_addEquiv_values
    (h : ∀ a, ∃ b' : ℤ, ∀ᶠ d in atTop, s.le b' (e.obj (B d a)) ∧
      (∀ {T T' : 𝒞} (r : e.obj (B d a) ⟶ T) (f : T ⟶ T') x, 𝒪 d T → 𝒪 d T' →
        Φ d a x (r ≫ f) = Φ d a x r ≫ f) ∧
      (∀ {T : 𝒞} (r : e.obj (B d a) ⟶ T) x x', 𝒪 d T → Φ d a (x + x') r = Φ d a x r + Φ d a x' r) ∧
      (∀ {A T : 𝒞} (i : A ⟶ e.obj (B d a)) (r : e.obj (B d a) ⟶ T) (δ : T ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk i r δ ∈ distTriang 𝒞 → 𝒪 d T → (𝒪 d).leftOrthogonal A →
          Bijective fun x => Φ d a x r) ∧
      (∀ {T : 𝒞} (r : e.obj (B (d + 1) a) ⟶ T) x, 𝒪 (d + 1) T → m d ≫ Φ (d + 1) a x r =
        (adjW.homEquiv _ _).symm (Φ d a x (adjW.homEquiv _ _ (g d a ≫ r)))) ∧
      S.map (g d a) ≫ (ω (d + 1) a).hom =
        w.hom.app _ ≫ V ◁ (ω d a).hom ≫ (α_ _ _ _).inv ≫ b d a ▷ A ∧
      κ d ▷ B d a ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ b d a ≫ ρ (d + 1) a = ρ d a) :
    ∃ θ : ∀ a, U a ≃+ (e.obj I ⟶ e.obj (M a)),
      ∀ {a a' : 𝒥} (f : U a → U a') (f' : M a ⟶ M a'), (∃ᶠ d in atTop, ∃ n : B d a ⟶ B d a',
        (∀ {T : 𝒞} (r : e.obj (B d a') ⟶ T) x, 𝒪 d T → Φ d a' (f x) r = Φ d a x (e.map n ≫ r)) ∧
          S.map (e.map n) ≫ (ω d a').hom = (ω d a).hom ≫ n ▷ A ∧ Q d ◁ n ≫ ρ d a' = ρ d a ≫ f') →
            ∀ x, θ a' (f x) = θ a x ≫ e.map f' := by
  let H := preadditiveCoyoneda.obj (op I)
  let γ (d : ℕ) (a : 𝒥) : (I ⟶ Q d ⊗ S.obj (e.obj (B d a))) →+ (I ⟶ M a ⊗ A) :=
    Preadditive.rightComp _ (Q d ◁ (ω d a).hom ≫ (α_ _ _ _).inv ≫ ρ d a ▷ A)
  have hj (d : ℕ) : ((q d ≫ Q d ◁ adj.unit.app (D d)) ≫ (multipleStep w κ d).app _) ≫
      Q (d + 1) ◁ S.map (m d) = q (d + 1) ≫ Q (d + 1) ◁ adj.unit.app (D (d + 1)) := by
    change ((q d ≫ Q d ◁ adj.unit.app (D d)) ≫ κ d ▷ S.obj (e.obj (D d)) ≫ (α_ _ _ _).hom ≫
      Q (d + 1) ◁ w.inv.app _) ≫ Q (d + 1) ◁ S.map (m d) = _
    have h₁ : Q d ◁ adj.unit.app (D d) ≫ κ d ▷ S.obj (e.obj (D d)) ≫ (α_ _ _ _).hom =
        κ d ▷ D d ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ V ◁ adj.unit.app (D d) := by
      rw [← associator_naturality_right]
      exact whisker_exchange_assoc (κ d) (adj.unit.app (D d)) _
    rw [← hq, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, reassoc_of% h₁, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hm]
  have hS₀ (b : ℤ) : ∀ᶠ d in atTop, ∀ A, s.le b A → (𝒪 d).leftOrthogonal A →
      IsZero ((S ⋙ tensorLeft (Q d) ⋙ H).obj A) := (hS b).mono fun d h A hA hA' =>
    have : Subsingleton ((S ⋙ tensorLeft (Q d) ⋙ H).obj A) :=
      ⟨fun f g => (h A hA hA' f).trans (h A hA hA' g).symm⟩
    AddCommGrpCat.isZero_of_subsingleton _
  have hS₁ (b : ℤ) : ∀ᶠ d in atTop, ∀ T, s.le b T → 𝒪 d T → Bijective fun f : e.obj (D d) ⟶ T =>
      ((S ⋙ tensorLeft (Q d) ⋙ H).map f) (q d ≫ Q d ◁ adj.unit.app (D d)) :=
    (hS' b).mono fun d h T hT hT' => by
      refine (congrArg Bijective (funext fun f => ?_)).mp
        ((h T hT hT').comp (adj.homEquiv _ _).bijective)
      change q d ≫ Q d ◁ adj.homEquiv _ _ f = (q d ≫ Q d ◁ adj.unit.app (D d)) ≫ Q d ◁ S.map f
      simp [adj.homEquiv_unit]
  have hγ (a : 𝒥) (v : I ⟶ M a ⊗ A) : ∃ᶠ d in atTop, ∃ v', γ d a v' = v := by
    refine (hM a v).mono fun d ⟨v', hv⟩ => ⟨v' ≫ (α_ _ _ _).hom ≫ Q d ◁ (ω d a).inv, ?_⟩
    change (v' ≫ (α_ _ _ _).hom ≫ Q d ◁ (ω d a).inv) ≫
      Q d ◁ (ω d a).hom ≫ (α_ _ _ _).inv ≫ ρ d a ▷ A = v
    simp [← hv]
  have hγ' (a : 𝒥) : ∀ᶠ n in atTop, (∀ d ≥ n, Injective
      ((Functor.whiskerRight (multipleStep w κ d) H).app (e.obj (B d a)) ≫
        (S ⋙ tensorLeft (Q (d + 1)) ⋙ H).map (g d a))) → Injective (γ n a) := by
    obtain ⟨b', h⟩ := h a
    obtain ⟨n₀, h⟩ := eventually_atTop.1 h
    let θ (d : ℕ) : Q d ⊗ S.obj (e.obj (B d a)) ≅ (Q d ⊗ B d a) ⊗ A :=
      whiskerLeftIso (Q d) (ω d a) ≪≫ (α_ _ _ _).symm
    refine ((hM' a).and (eventually_ge_atTop n₀)).mono fun n ⟨h', hn⟩ hi =>
      (injective_iff_map_eq_zero _).2 fun (v : I ⟶ Q n ⊗ S.obj (e.obj (B n a))) hv => ?_
    have h₃ (d : ℕ) (hd : d ≥ n) (v : I ⟶ (Q d ⊗ B d a) ⊗ A)
        (hv : v ≫ (κ d ▷ B d a ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ b d a) ▷ A = 0) : v = 0 := by
      have h₄ := multipleStep_comp w κ d _ _ (h d (hn.trans hd)).2.2.2.2.2.1
      have h₅ : v ≫ (θ d).inv = 0 := (injective_iff_map_eq_zero (AddCommGrpCat.Hom.hom _)).1
          (hi d hd) _ <| by
        change ((v ≫ (θ d).inv) ≫ (multipleStep w κ d).app _) ≫ Q (d + 1) ◁ S.map (g d a) = 0
        rw [← cancel_mono (θ (d + 1)).hom, Limits.zero_comp, ← hv]
        change _ ≫ Q (d + 1) ◁ (ω (d + 1) a).hom ≫ (α_ _ _ _).inv = _
        simp only [Category.assoc, h₄]
        simp [θ]
      rw [← cancel_mono (θ d).inv, h₅, Limits.zero_comp]
    replace hv : v ≫ Q n ◁ (ω n a).hom ≫ (α_ _ _ _).inv ≫ ρ n a ▷ A = 0 := hv
    refine (cancel_mono (θ n).hom).1 ((h' h₃ _ ?_).trans Limits.zero_comp.symm)
    change (v ≫ Q n ◁ (ω n a).hom ≫ (α_ _ _ _).inv) ≫ ρ n a ▷ A = 0
    simpa only [Category.assoc] using hv
  obtain ⟨θ, hθ⟩ := exists_addEquiv_of_transfers (Ψ := fun d => S ⋙ tensorLeft (Q d) ⋙ H)
    (κ := fun d => Functor.whiskerRight (multipleStep w κ d) H) (y := fun d => e.obj (D d)) (m := m)
    (j := fun d => q d ≫ Q d ◁ adj.unit.app (D d)) (F := fun d a => e.obj (B d a)) (g := g)
    (γ := γ) adjW h𝒪 h𝒪' hW hS₀ hj hS₁ hγ hγ' Φ fun a => (h a).imp fun b' h => h.mono
      fun d ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨h₁, h₂, h₃, h₄, h₅, fun v => by
        change I ⟶ Q d ⊗ S.obj (e.obj (B d a)) at v
        change ((v ≫ (multipleStep w κ d).app _) ≫ Q (d + 1) ◁ S.map (g d a)) ≫
          Q (d + 1) ◁ (ω (d + 1) a).hom ≫ (α_ _ _ _).inv ≫ ρ (d + 1) a ▷ A =
            v ≫ Q d ◁ (ω d a).hom ≫ (α_ _ _ _).inv ≫ ρ d a ▷ A
        have h₈ := multipleStep_comp w κ d _ _ h₆ =≫ ρ (d + 1) a ▷ A
        simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, h₇] at h₈ ⊢
        rw [h₈]⟩
  let ψ (B : 𝒮) : (I ⟶ B ⊗ A) ≃+ (e.obj I ⟶ e.obj B) :=
    AddEquiv.trans (AddEquiv.mk' (ν.app B).symm.homToEquiv fun f g => Preadditive.add_comp ..)
      (adj.homAddEquiv _ _).symm
  have hψ {B B' : 𝒮} (x : I ⟶ B ⊗ A) (f : B ⟶ B') : ψ B' (x ≫ f ▷ A) = ψ B x ≫ e.map f := by
    have h₁ : f ▷ A ≫ ν.inv.app B' = ν.inv.app B ≫ S.map (e.map f) := ν.inv.naturality f
    change (adj.homEquiv _ _).symm ((x ≫ f ▷ A) ≫ ν.inv.app B') =
      (adj.homEquiv _ _).symm (x ≫ ν.inv.app B) ≫ e.map f
    rw [← adj.homEquiv_naturality_right_symm, Category.assoc, h₁, Category.assoc]
  refine ⟨fun a => (θ a).trans (ψ (M a)), fun {a a'} f f' hf v => ?_⟩
  refine (congrArg (ψ (M a')) (hθ f (fun v => v ≫ f' ▷ A) (hf.mono fun d ⟨n, h₁, h₂, h₃⟩ =>
    ⟨e.map n, h₁, fun v => ?_⟩) v)).trans (hψ _ f')
  change I ⟶ Q d ⊗ S.obj (e.obj (B d a)) at v
  change (v ≫ Q d ◁ S.map (e.map n)) ≫ Q d ◁ (ω d a').hom ≫ (α_ _ _ _).inv ≫ ρ d a' ▷ A =
    (v ≫ Q d ◁ (ω d a).hom ≫ (α_ _ _ _).inv ≫ ρ d a ▷ A) ≫ f' ▷ A
  simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← h₃]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc, associator_inv_naturality_middle_assoc]

variable
  -- the restrictions
  {ℰ : ℕ → Type*} [∀ d, Category* (ℰ d)] [∀ d, Preadditive (ℰ d)] {P : ∀ d, 𝒞 ⥤ ℰ d}
  [∀ d, (P d).Additive] (hP : ∀ᶠ d in atTop, ∀ Y, ∃ T, 𝒪 d T ∧ Nonempty ((P d).obj T ≅ Y) ∧
    ∀ S, 𝒪 d S → ∀ f : (P d).obj S ⟶ (P d).obj T, ∃ g, (P d).map g = f)
  {𝒩 : Type*} [Category* 𝒩] [Preadditive 𝒩] {R : ∀ d, 𝒩 ⥤ ℰ d} [∀ d, (R d).Additive]
  (σ : ∀ d {Y : 𝒩} {T : 𝒞}, ((R (d + 1)).obj Y ⟶ (P (d + 1)).obj T) →
    ((R d).obj Y ⟶ (P d).obj (W'.obj T)))
  (hσ : ∀ᶠ d in atTop, ∀ {Y Y' T} (f : Y ⟶ Y') t, 𝒪 (d + 1) T →
    σ d (T := T) ((R (d + 1)).map f ≫ t) = (R d).map f ≫ σ d t)
  {z : 𝒩} (c₀ : ∀ d {T}, (e.obj (D d) ⟶ T) → ((R d).obj z ⟶ (P d).obj T))
  (hc₀ : ∀ᶠ d in atTop, IsDualPair (𝒪 d) (P d) (c₀ d) ∧ ∀ {T} r, 𝒪 (d + 1) T →
    c₀ d (adjW.homEquiv _ _ (m d ≫ r)) = σ d (c₀ (d + 1) (T := T) r))
  {Z : 𝒥 → 𝒩} (c : ∀ d a {T}, (e.obj (B d a) ⟶ T) → ((R d).obj (Z a) ⟶ (P d).obj T))

include h𝒪 h𝒪' ν hW hq hm hS hS' hM hM' hP hσ hc₀ in
/-- **Values as colimits of values at deep objects**: the maps from `e I` to `e M` are the maps from
`z` to `Z`. -/
theorem exists_addEquiv_of_isDualPair
    (h : ∀ a, ∃ b' : ℤ, ∀ᶠ d in atTop, s.le b' (e.obj (B d a)) ∧
      (IsDualPair (𝒪 d) (P d) (c d a) ∧ ∀ {T} r, 𝒪 (d + 1) T →
        c d a (adjW.homEquiv _ _ (g d a ≫ r)) = σ d (c (d + 1) a (T := T) r)) ∧
      Bijective ((R d).map : (z ⟶ Z a) → _) ∧
      S.map (g d a) ≫ (ω (d + 1) a).hom =
        w.hom.app _ ≫ V ◁ (ω d a).hom ≫ (α_ _ _ _).inv ≫ b d a ▷ A ∧
      κ d ▷ B d a ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ b d a ≫ ρ (d + 1) a = ρ d a) :
    ∃ θ : ∀ a, (z ⟶ Z a) ≃+ (e.obj I ⟶ e.obj (M a)),
      ∀ {a a' : 𝒥} (f : Z a ⟶ Z a') (f' : M a ⟶ M a'), (∃ᶠ d in atTop, ∃ n : B d a ⟶ B d a',
        (∀ {T} r, 𝒪 d T → c d a (e.map n ≫ r) = (R d).map f ≫ c d a' (T := T) r) ∧
          S.map (e.map n) ≫ (ω d a').hom = (ω d a).hom ≫ n ▷ A ∧ Q d ◁ n ≫ ρ d a' = ρ d a ≫ f') →
            ∀ x, θ a' (x ≫ f) = θ a x ≫ e.map f' := by
  let Φ (d : ℕ) (a : 𝒥) (x : z ⟶ Z a) {T : 𝒞} (r : e.obj (B d a) ⟶ T) : e.obj (D d) ⟶ T :=
    invFun (c₀ d) ((R d).map x ≫ c d a r)
  have hΦ {d : ℕ} (hd : IsDualPair (𝒪 d) (P d) (c₀ d)) {a : 𝒥} (x : z ⟶ Z a) {T : 𝒞}
      (hT : 𝒪 d T) (r : e.obj (B d a) ⟶ T) : c₀ d (Φ d a x r) = (R d).map x ≫ c d a r :=
    invFun_eq ((hd.bijective hT).2 _)
  obtain ⟨θ, hθ⟩ := exists_addEquiv_values h𝒪 h𝒪' adj ν adjW hW w κ hq hm hS hS' hM hM' Φ
    fun a => (h a).imp fun b' h => by
      filter_upwards [h, hc₀, (tendsto_add_atTop_nat 1).eventually hc₀, h𝒪, hP, hσ, hW]
        with d ⟨h₁, ⟨h₂, h₃⟩, h₄, h₅⟩ ⟨h₆, h₇⟩ ⟨h₈, _⟩ h𝒪 hP hσ hW
      refine ⟨h₁, fun r f x hT hT' => (h₆.bijective hT').1 ?_, fun r x x' hT =>
        (h₆.bijective hT).1 ?_, fun {A T} i r δ hr hT hA => ?_, fun {T} r x hT => ?_, h₅⟩
      · rw [hΦ h₆ x hT', h₆.map_comp hT hT', hΦ h₆ x hT, h₂.map_comp hT hT', Category.assoc]
      · obtain ⟨A₀, T₀, a₀, r₀, δ₀, h₀, hT₀, hA₀⟩ := h𝒪 (e.obj (D d))
        rw [h₆.map_add h₀ hT₀ hA₀ hT, hΦ h₆ _ hT, hΦ h₆ x hT, hΦ h₆ x' hT, (R d).map_add,
          Preadditive.add_comp]
      · have := h₂.isIso hr hT hA hP
        refine (Bijective.of_comp_iff' (h₆.bijective hT) _).1 ?_
        refine (congrArg Bijective (funext fun x => (hΦ h₆ x hT r).symm)).mp
          (((asIso (c d a r)).homToEquiv (Z := (R d).obj z)).bijective.comp h₄)
      · rw [← (adjW.homEquiv _ _).apply_eq_iff_eq, Equiv.apply_symm_apply]
        refine (h₆.bijective (hW T hT)).1 ?_
        rw [h₇ _ hT, hΦ h₈ x hT, hσ _ _ hT, ← h₃ _ hT, hΦ h₆ x (hW T hT)]
  refine ⟨θ, fun {a a'} f f' hf => hθ (fun x => x ≫ f) f' ?_⟩
  refine (hf.and_eventually hc₀).mono fun d ⟨⟨n, h₁, h₂⟩, h₃, _⟩ => ⟨n, fun {T} r x hT => ?_, h₂⟩
  refine (h₃.bijective hT).1 ?_
  rw [hΦ h₃ _ hT, hΦ h₃ _ hT, h₁ _ hT, Functor.map_comp, Category.assoc]

end Values

end SatakeTheory.MainEquivalence
